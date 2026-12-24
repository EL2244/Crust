import Ml87.Glaze.MoulinUnaided.Bytes.Witness
import Ml87.Glaze.MoulinUnaided.Bytes.Paths
import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
-- A copy of `MoulinUnaided.Bytes.Played`, cut to what is used here, with no constant changed.
/-! # The witness and the control -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type}
attribute [local irreducible] ZMod

/-! ## The relay -/
def Plain (t : Moulin.Engine.Task G) : Move F Γ → Prop
  | .start _ t' => t' = t | .begin _ ns => ns = Witness.nonces t | .reply _ r .. => r.nonces = Witness.nonces t ∧ r.body.y = 0 | _ => True
theorem speaks_of {P home no} {A : Prog (Move F Γ) Move.Reply α} {S} (h : Safe (Plain ⟨.batch P home no 4⟩) A S) {τ : Told G}
    (a : ∀ t ∈ τ.tasks, t = ⟨.batch P home no 4⟩) (b : ∀ c, ∀ ns ∈ τ.nonces c, ns = Witness.nonces ⟨.batch P home no 4⟩) : Speaks (skipping G) A τ := by
  induction A generalizing τ with
  | ret => trivial
  | draw d k ih => exact fun y => ih y (h y) a b
  | ask x k ih =>
    have task {c t} (m : t ∈ τ.tasks[c]?) := a t (List.mem_of_getElem? m)
    cases x with
    | start j t =>
      obtain rfl : t = _ := h.1
      refine ⟨⟨Finset.empty_subset _, nofun, rfl⟩, fun y => ih y (h.2 y) ?_ (by cases y <;> exact b)⟩
      cases y
      exacts [a, fun t m => (List.mem_append.1 m).elim (a t) List.mem_singleton.1]
    | begin c ns =>
      refine ⟨fun t m => by rw [task m]; rfl, fun y => ih y (h.2 y) (by cases y <;> exact a) ?_⟩
      cases y
      · exact b
      · intro c' ns' m
        by_cases q : c' = c
        · subst q; exact (by simpa [Told.after] using m : ns = ns').symm.trans h.1
        · exact b c' ns' (by simpa [Told.after, q] using m)
    | reply c r =>
      refine ⟨fun t m ns n => ⟨?_, h.1.2, rfl⟩, fun y => ih y (h.2 y) (by cases y <;> exact a) (by cases y <;> exact b)⟩
      show (if _ then _ else _) = ns
      split_ifs
      exacts [rfl, h.1.1.trans (b c ns n).symm]
    | _ => exact ⟨trivial, fun y => ih y (h.2 y) a b⟩
theorem safe_turn {t : Moulin.Engine.Task G} (l) (d : β) {f} (h : ∀ c j, Safe (Plain t) (f c j) fun _ => True) :
    Safe (Plain (F := F) (Γ := Γ) t) (Witness.turn l d f) fun _ => True := safe_map.2 (Safe.mapM _ fun _ _ => h _ _)
/-- A move of the later protocol. -/
def Later : Move F Γ → Prop | .base _ => True | _ => False
theorem speaks_after {B} {W : Writing G B} {p : Prog (Move F Γ) Move.Reply α} {f : α → Prog (Move F Γ) Move.Reply β} {S τ} (h : Safe Later p S)
    (g : ∀ a, Speaks W (f a) τ) : Speaks W (p >>= f) τ := by
  induction p with
  | ret a => exact g a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | base => exact ⟨trivial, fun y => ih y (h.2 y)⟩
    | _ => exact h.1.elim
theorem Safe.plain {t : Moulin.Engine.Task G} {p : Prog (Move F Γ) Move.Reply α} {S} (h : Safe Later p S) : Safe (Plain t) p S := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | base => exact ⟨trivial, fun y => ih y (h.2 y)⟩
    | _ => exact h.1.elim
theorem relay_then {P home no L n v x} {q : Prog (Move F Γ) Move.Reply α} (h : Safe Later q fun _ => True) :
    Speaks (skipping G) (Witness.relay (F := F) (Γ := Γ) ⟨.batch P home no 4⟩ L n v x >>= fun _ => q) .empty := by
  refine speaks_of (P := P) (home := home) (no := no) (S := fun _ => True) (safe_bind.2 (Safe.mono (S := fun _ => True) ?_ fun _ _ => h.plain)) nofun nofun
  refine safe_bind.2 ((safe_turn _ _ fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).mono fun _ _ => safe_bind.2
    ((safe_turn _ _ fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).mono fun y _ => safe_bind.2 (Safe.mono (S := fun _ => True) ?_ fun _ _ => ?_)))
  · generalize List.range n = l
    induction l generalizing y with
    | nil => trivial
    | cons k l ih =>
      rw [List.foldlM_cons]
      exact safe_bind.2 ((safe_turn _ _ fun _ _ => by exact ⟨⟨rfl, rfl⟩, fun _ => trivial⟩).mono fun y _ => ih y)
  · cases List.head? _
    exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem relaySpeaks : RelaySpeaks := fun _ _ _ _ _ _ _ _ _ _ _ _ _ p _ _ => relay_then ((safe_true p).via fun _ _ => by exact ⟨trivial, fun _ => trivial⟩)

/-! ## The control -/
section
variable {Q Q' : Type} {R : Q → Type}
theorem pr_le_one (E : Env Q R) (p : Prog Q R Prop) : E.Pr p ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _)
/-- Each path makes the call x. -/
def Meets (x : Q) : Prog Q R α → Prop
  | .ret _ => False | .draw _ k => ∀ b, Meets x (k b) | .ask y k => y = x ∨ ∀ r, Meets x (k r)
theorem Meets.left {x} {p : Prog Q R α} (h : Meets x p) (f : α → Prog Q R β) : Meets x (p.bind f) := by
  induction p with
  | ret => exact h.elim
  | draw d k ih => exact fun b => ih b (h b)
  | ask y k ih => exact h.imp id fun h r => ih r (h r)
theorem Safe.right {x P} {p : Prog Q R α} {f : α → Prog Q R β} (h : Safe P p fun a => Meets x (f a)) : Meets x (p.bind f) := by
  induction p with
  | ret => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask y k ih => exact .inr fun r => ih r (h.2 r)
theorem anyway {x} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Meets x (f a)) : Meets x (p.bind f) := ((safe_true p).mono fun a _ => h a).right
theorem Safe.and {P} {p : Prog Q R α} {S S'} (h : Safe P p S) (g : Safe P p S') : Safe P p fun a => S a ∧ S' a := by
  induction p with
  | ret => exact ⟨h, g⟩
  | draw d k ih => exact fun b => ih b (h b) (g b)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r) (g.2 r)⟩
theorem All.and {p : Coin.Prog Q R α} {S S'} (h : All p S) (g : All p S') : All p fun a => S a ∧ S' a := by
  induction p with
  | ret => exact ⟨h, g⟩
  | coin d k ih => exact fun b => ih b (h b) (g b)
  | ask y k ih => exact fun r => ih r (h r) (g r)
variable {V : Q → Type} {V' : Q' → Type} {ν : (z : Q') → PMF (V' z)}
theorem keeps_fills (x y) (T) (h : y = .inr x ∨ T x ≠ none) : Safe (fun _ => True) (keeps (V := V) ν y T) fun r => r.2 x ≠ none := by
  rcases y with y | y
  · exact ⟨trivial, fun _ => h.resolve_left nofun⟩
  · rw [keeps]
    split
    · rename_i e
      exact h.elim (fun c => by cases c; simp [Safe, Pure.pure, e]) id
    · intro v
      by_cases c : x = y
      · subst c; simp [Safe, Prog.bind]
      · show update T y (some v) x ≠ none
        rw [update_of_ne c]; exact h.resolve_left fun e => c (Sum.inr.inj e).symm
theorem Meets.keeps {x} {p : Prog (Q ⊕ Q') (Two V V') α} (h : Meets (.inr x) p) (T) :
    Safe (fun _ => True) (p.serve (keeps ν) T) fun r => r.2 x ≠ none := by
  induction p generalizing T with
  | ret => exact h.elim
  | draw d k ih => exact fun b => ih b (h b) T
  | ask y k ih =>
    refine safe_bind.2 (h.elim (fun e => (keeps_fills x y T (.inl e)).mono fun r t => ?_) fun h => (safe_true _).mono fun r _ => ih r.1 (h _) _)
    exact ((safe_true _).serve (I := fun T => T x ≠ none) (fun y T _ t => keeps_fills x y T (.inr t)) t).mono fun _ e => e.2
end

variable {ρ : Rules G} {s : Crs G} {K : After F α} {L : Limits} {W₀ : Moulin.Engine.Party G → Matrix}
theorem all_advance (e) {p : PartyProg G β} (h : Moulin.Engine.Quiet p) : All (advance (F := F) e p) (·.isLeft) := by
  induction p with
  | ret => rfl
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => cases x with
    | draw l => exact fun z => ih z (h.2 z)
    | send m => exact absurd h.1 (by simp)
theorem below_op {x : Op F} {z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan} {S : x.Ans × Parties G → Prop} (h : All (parties ρ s x z.1.1) S) :
    Safe (fun _ => True) (below ρ s K (.inl x) z) fun r => S (r.1, r.2.1.1) :=
  safe_map.2 (((h.safe.serve (I := fun _ => True) (fun _ _ _ _ => safe_true _) trivial).mono fun _ e => e.1).via fun _ _ => safe_true _)
variable (ρ s K L W₀) in
abbrev moved (x : Move F Γ) (w : Desk G) (z) := (wire L W₀ x w).serve (below ρ s K) z
theorem start_go {j P home no k w z} (ok : (⟨.batch P home no k⟩ : Moulin.Engine.Task G).Ok) (hj : j ∈ P \ G.C) (hc : z.1.1.runs.length < ρ.nb)
    (hm : w.seeded (home, no % (L.tries + 1)) ≠ none) : Safe (fun _ => True) (moved (Γ := Γ) ρ s K L W₀ (.start j ⟨.batch P home no k⟩) w z)
    fun r => r.1.2.seeded = w.seeded ∧ ∃ a : Moulin.Engine.Run G, a.party = j ∧ a.dg = (⟨.batch P home no k⟩, []) ∧ r.2.1.1.runs = z.1.1.runs ++ [a] := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hm
  have starts (M) : All (parties (F := F) ρ s (.start j ⟨.batch P home no k⟩ M) z.1.1) (·.1 ≠ none) := by
    refine all_bind.2 ?_
    rw [answer, if_pos ⟨ok, by simpa [Moulin.Engine.Task.old, Moulin.Engine.Task.new, Moulin.Engine.Task.to] using hj, hc, fun c => nomatch c.2⟩]
    refine all_bind.2 ((all_advance _ (Quiet.drawn j)).mono fun y e => ?_)
    rcases y with x | _
    swap; · cases e
    refine (all_settle ..).mono fun r ⟨_, _, _, _, _, h5⟩ c => h5 ?_ (Option.map_eq_none_iff.1 c)
    split_ifs
    exacts [sends_first .., sends_first .., newcomer_sends ..]
  rw [moved, wire]
  show Safe _ (Prog.serve (below ρ s K) (match w.matrices L W₀ ⟨.batch P home no k⟩ with | some W => _ | _ => _) z) _
  simp only [Desk.matrices, hu, Option.map_some]
  rw [if_pos fun c => nomatch c.2]
  refine safe_bind.2 ((below_op ((starts _).and (all_parties _ _))).mono fun r ⟨ne, e⟩ => ?_)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨y, z'⟩ := r
  cases (hm : y = some m)
  exact ⟨rfl, (e.resolve_left fun c => ne c.1).2.2⟩
/-- The primitives leave the runs as they are. -/
theorem prim_stays (x : Prim Γ) (z) : Safe (fun _ => True) ((prim (F := F) x).serve (below ρ s K) z) fun r => r.2.1 = z.1 :=
  safe_bind.2 (safe_map.2 ((safe_true _).mono fun _ _ => (rfl : z.1 = z.1)))
theorem prims_stay {ι : Type} {f : ι → Code F Γ β} (h : ∀ x z, Safe (fun _ => True) ((f x).serve (below ρ s K) z) fun r => r.2.1 = z.1) :
    ∀ (l : List ι) (z), Safe (fun _ => True) ((l.mapM f).serve (below ρ s K) z) fun r => r.2.1 = z.1
  | [], _ => rfl
  | x :: l, z => by
    rw [List.mapM_cons, Common.serve_seq]
    refine safe_bind.2 ((h x z).mono fun r e => ?_)
    rw [Common.serve_seq]
    exact safe_bind.2 ((prims_stay h l r.2).mono fun _ e' => e'.trans e)
theorem pass_go {c v tags w z} : Safe (fun _ => True) (moved (Γ := Γ) ρ s K L W₀ (.pass c v tags) w z) fun r => r.1.2 = w ∧ r.2.1.1.runs = z.1.1.runs := by
  rw [moved, wire]
  show Safe _ (Prog.serve (below ρ s K) (match (z.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))[c]? with | some (i, d, _) => _ | _ => _) z) _
  split
  swap; · exact ⟨rfl, rfl⟩
  split_ifs
  swap; · exact ⟨rfl, rfl⟩
  rename_i i d _ _ _
  rw [tested, Common.serve_seq, Common.serve_map]
  refine safe_bind.2 (safe_map.2 ((prims_stay (fun j => prim_stays (.test .final j i d [] (tags j))) _ z).mono fun r e => ?_))
  dsimp only
  split_ifs
  · exact safe_bind.2 ((below_op (all_parties _ _)).mono fun _ e' => ⟨rfl, e'.trans (by rw [e])⟩)
  · exact ⟨rfl, by rw [e]⟩
theorem pass_meets {c v tags w z i} {a : Moulin.Engine.Run G} (ha : z.1.1.runs[c]? = some a) (few : (a.dg.1.old ∪ a.dg.1.new).card ≤ 256) (hi : i ∈ a.dg.1.old \ G.C)
    (ne : i ≠ a.party) : let x := .inl (.final, i, a.party, between i a.party a.dg, [])
    Meets (.inr (handle x, x)) (moved (Γ := Γ) ρ s K L W₀ (.pass c v tags) w z) := by
  intro x
  rw [moved, wire]
  show Meets _ (Prog.serve (below ρ s K) (match (z.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))[c]? with | some (i, d, _) => _ | _ => _) z)
  simp only [List.getElem?_map, ha, Option.map_some]
  rw [if_pos few, tested, Common.serve_seq, Common.serve_map]
  refine .left (.left ?_ _) _
  have m : i ∈ ((Echo.final.senders a.dg.1).erase a.party).sort (· ≤ ·) := by simp [Echo.senders, ne, (Finset.mem_sdiff.1 hi).1]
  generalize ((Echo.final.senders a.dg.1).erase a.party).sort (· ≤ ·) = l at m
  clear ha
  induction l generalizing z with
  | nil => cases m
  | cons j l ih =>
    rw [List.mapM_cons, Common.serve_seq]
    rcases List.mem_cons.1 m with rfl | m
    · refine .left (.left (.left ?_ _) _) _
      rw [primitives, stream, if_neg (Finset.mem_sdiff.1 hi).2]
      exact .inl rfl
    · refine anyway _ fun r => ?_
      rw [Common.serve_seq]
      exact .left (ih m) _
theorem needed : Needed := fun G F Γ α H ρ L w₀ K i j P home no v a bytes ok hi hj ne few two seeded => by
  let x (k : ℕ) : Input G (Digest G) (Name G) := .inl (.final, i, j, between i j (⟨.batch P home no k⟩, []), [])
  have ok8 : (⟨.batch P home no 8⟩ : Moulin.Engine.Task G).Ok := ⟨ok.1, ok.2.1, ok.2.2.1, by decide, by decide, by decide⟩
  have meet {k c w z} {b : Moulin.Engine.Run G} (hb : z.1.1.runs[c]? = some b) (p : b.party = j) (d : b.dg = (⟨.batch P home no k⟩, [])) (s W₀) :
      Meets (.inr (handle (x k), x k)) (moved (Γ := Γ) ρ s K L W₀ (.pass c v default) w z) := by
    have := pass_meets (Γ := Γ) (ρ := ρ) (s := s) (K := K) (L := L) (W₀ := W₀) (v := v) (tags := default) (w := w) (i := i) hb
      (by rw [d]; simpa [Moulin.Engine.Task.old, Moulin.Engine.Task.new, Moulin.Engine.Task.to] using few) (by rw [d]; exact hi) (p ▸ ne)
    rwa [p, d] at this
  have both (k) (hk : k = 4 ∨ k = 8) : Meets (.inr (handle (x k), x k)) (openFrom ρ L w₀ K (twice (Γ := Γ) j P home no v a)) := by
    unfold openFrom
    generalize (constants : Open K Γ (Crs G)) = q
    refine anyway q fun s => anyway _ fun ⟨y, σ⟩ => Meets.left (p := (Prod.fst <$>
      (twice (Γ := Γ) j P home no v a (y, s)).serve (wire L s.W) (w₀ s)).serve (below ρ s K) ((⟨[], [], 0⟩, σ), fun _ _ _ => default, .init _)) ?_ _
    rw [Common.serve_map]
    refine .left ?_ _
    rw [twice, Prog.serve, _root_.Common.Law.serve_bind]
    refine Safe.right ((start_go ok hj (by show 0 < _; omega) (seeded s)).mono fun r ⟨e1, b, p, d, l⟩ => ?_)
    rw [Prog.serve, _root_.Common.Law.serve_bind]
    rcases hk with rfl | rfl
    · exact .left (meet (by rw [l]; rfl) p d ..) _
    refine Safe.right (pass_go.mono fun r' ⟨e2, l'⟩ => ?_)
    rw [Prog.serve, _root_.Common.Law.serve_bind]
    refine Safe.right ((start_go ok8 hj (by rw [l', l]; show 1 < _; omega) (by rw [e2, e1]; exact seeded s)).mono fun r'' ⟨_, b', p', d', l''⟩ => ?_)
    rw [Prog.serve, _root_.Common.Law.serve_bind]
    exact .left (meet (by rw [l'', l', l]; rfl) p' d' ..) _
  generalize openFrom ρ L w₀ K (twice (Γ := Γ) j P home no v a) = D at both ⊢
  have full : ∀ r ∈ ((Env.random K.ν).law (D.serve (keeps fun _ => unif _) fun _ => none)).support,
      r.2 (handle (x 4), x 4) ≠ none ∧ r.2 (handle (x 8), x 8) ≠ none :=
    (((both 4 (.inl rfl)).keeps fun _ => none).and ((both 8 (.inr rfl)).keeps fun _ => none)).law (.random K.ν)
  unfold toHash
  generalize D.serve (keeps fun _ => unif _) (fun _ => none) = p at full ⊢
  refine (collision_bind _ Γ.hash p _).trans (le_antisymm (pr_le_one ..) (le_of_eq_of_le ?_ (Env.pr_mono_map (A := fun _ => True) _ _ fun r m _ => ?_)))
  · rw [Env.Pr, Env.law_map, show (fun _ => True) = const _ True from rfl, PMF.map_const]; simp
  have served (k) : Γ.Hashes (.inl (.inl (⟨.batch P home no k⟩, fun _ => .inr 0))) (x k) := by
    have b : between i j (⟨.batch P home no k⟩, []) = (⟨.batch P home no k⟩, []) := by unfold between; split_ifs <;> rfl
    refine .inl ⟨[], (List.mem_tails ..).2 List.nil_suffix, ?_⟩
    rw [b]; rfl
  exact (chosen (p := fun p : Hashed G × Hashed G => (∃ x, r.2 x ≠ none ∧ Γ.Hashes p.1 x.2) ∧ (∃ x, r.2 x ≠ none ∧ Γ.Hashes p.2 x.2) ∧ p.1 ≠ p.2 ∧
    Γ.hash p.1 = Γ.hash p.2) _ ⟨(_, _), ⟨_, (full r m).1, served 4⟩, ⟨_, (full r m).2, served 8⟩, by simp, by rw [bytes]; rfl⟩).2.2
end MoulinUnaided.EngineWire.Bytes
