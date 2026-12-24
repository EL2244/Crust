import Flurry.Witness.Setup
import Flurry.Proof.StrongRead
/-! # The honest run of the full game -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup Strong
section
variable {G : Setting} {g : (z : Bytes ⊕ GIn G) → Low G z} {a : Rho × Mat} {α β : Type} {d : Desk G echo openKem} {s : St G}
  {S : Strings G openKem} {own : Party G → PairKey}
abbrev Plan (G : Setting) := OptionT (Prog (Move G echo openKem) Move.Reply)
variable (g a S own) in
/-- The plan runs to its end, and Post holds of its result, the desk and the state below. -/
def Runs (p : Plan G α) (d : Desk G echo openKem) (s : St G) (Post : α → Desk G echo openKem → St G → Prop) : Prop :=
  On g (fun r => ∃ x, r.1.1 = some x ∧ Post x r.1.2 r.2)
    ((p.run.serve (fun x => (host S False (fun _ => ()) own x).run) d).serve (lowHost a) s)
theorem runs_bind {P} {p : Plan G α} {f : α → Plan G β} (h : Runs g a S own p d s fun x e t => Runs g a S own (f x) e t P) :
    Runs g a S own (p >>= f) d s P := by
  rw [Runs, OptionT.run_bind, Option.elimM, serve_bind', serve_bind', on_bind]
  exact On.mono h (by rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h⟩; exact h)
theorem up_move {x P} (h : Under g a (host S False (fun _ => ()) own x) d s P) : Runs g a S own (OptionT.mk (call x)) d s P := by
  rw [Runs, OptionT.run_mk, serve_call]; exact h
theorem below' {x P} (h : Does g (step (own' a.2) a.1 a.2 x) s fun v t => P v d t) : Under g a (below x) d s P := under_below h.did
/-- The layer's test on a request of the game. -/
def Allowed (d : Desk G echo openKem) : Call G → Prop
  | .name .. | .peek | .vouch _ => False | .offer g i | .enter g i .. => d.h = some g ∧ i ∈ d.joined | _ => True
variable (g a S own d) in
/-- A coordinator that calls the game through the layer, whose desk stays as it is. A result counts only at that desk. -/
def through (ok : Call G → Prop) (h : ∀ x, ok x → Allowed d x) :
    Judge (M := Plan G) (fun x => OptionT.mk (call (Move.core x))) g a.1 a.2 ok where
  W p s P := Runs g a S own p d s fun x e t => e = d ∧ P x t
  bind {_ _ p f s P} h := runs_bind (On.mono h (by rintro _ ⟨x, e, rfl, h⟩; exact ⟨x, e, h⟩))
  pure h := ⟨_, rfl, rfl, h⟩
  ask {x _ _} k u := up_move ((under_bind ..).2 (under_get.2 ((under_bind ..).2 ((under_test _).2
    ⟨by have := h x k; cases x <;> exact this, under_below (On.mono u (by rintro _ ⟨v, e, h⟩; exact ⟨v, e, rfl, h⟩))⟩))))
theorem up_vouch {κ h k e P} {m : Mem G} {t : Secrets G} (hh : d.h = some h) (hk : m.keys κ = some k) (he : k.done = some e)
    (ok : k.made ∧ k.checked) (hp : P (some (S.vouch h (k.vouch e.1)))
      { d with signed := (k.i, S.vouch h (k.vouch e.1)) :: d.signed } (m.afterVouch k e.1, t)) :
    Runs g a S own (OptionT.mk (call (.vouch κ))) d (m, t) P := by
  refine up_move ?_
  simp only [host, under_bind, under_get, under_need]
  exact ⟨h, hh, below' (do_vouch hk he ok (below' (do_peek ⟨_, rfl, under_signs hp⟩)))⟩
theorem do_name {i p P} {m : Mem G} {t : Secrets G} (h : P () ({ m with named := update m.named i p }, t)) :
    Does g (step (own' a.2) a.1 a.2 (.name i p)) (m, t) P := ⟨_, rfl, h⟩
/-- The game's run, as one program on both hashes. -/
theorem run_eq {β : Type} (p : Rho × Mat → Prog (Call G ⊕ Ext G openKem) (Below G echo openKem)
    (Many G 1 × Prop × Desk G echo openKem)) (out : Many G 1 × Prop × Desk G echo openKem → Prop → Mem G → β) :
    Setup.run call (keyed (I := echo) (fun _ => ()) fun _ => ()) p out = aside GIn.law (do
      let a ← sample (unif (Rho × Mat)); let y ← (p a).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => out y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2)) := by
  have v {γ : Type} {h : (x : Bytes ⊕ GIn G) → Prog (Bytes ⊕ GIn G) (Low G) (Low G x)} (e : ∀ x, h x = call x)
      (q : Prog (Bytes ⊕ GIn G) (Low G) γ) : q.via h = q := by rw [show h = call from funext e, via_self]
  unfold Setup.run
  refine congrArg _ (congrArg (sample _ >>= ·) (funext fun a => ?_))
  dsimp only
  congr 1
  · congr 1; funext x s; cases x
    · exact v (by rintro (_ | _) <;> rfl) _
    · rfl
  · funext y
    exact congrArg (· >>= _) (v (by rintro (_ | _) <;> rfl) _)
theorem yields_on : Yields fun α (p : StateT (Secrets G) (Prog (Bytes ⊕ GIn G) (Low G)) α) x =>
    ∀ s P, P (x, s) → On g P (p s) where
  pure _ _ _ _ h := h
  bind _ _ p _ _ _ hp hf s P h := (on_bind (p s) _).2 (hp s _ (hf s P h))
theorem ends_eq (𝒜 : Adversary G echo openKem 1) (E : Many G 1 × Prop × Desk G echo openKem → Prop → Mem G → Prop) :
    ends S 𝒜 E = Pr (aside GIn.law (sample (unif (Party G → PairKey)) >>= fun own => do
      let a ← sample (unif (Rho × Mat))
      let y ← (front S False (fun _ => ()) own (fun _ => ()) 𝒜 a).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => E y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2))) :=
  congrArg Pr (congrArg (Prog.draw _) (funext fun _ => run_eq _ E))
end

variable {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row} {a : Rho × Mat} {out : Sig → Bytes × Sig}
  {g : (z : Bytes ⊕ GIn (group P π1 π2 piece row)) → Low (group P π1 π2 piece row) z}
  {S : Strings (group P π1 π2 piece row) openKem} {own : Fin 3 → PairKey}
variable (g a out) in
/-- The output holds the key and the message and signature that `out` makes, after both runs. -/
def Holds (f : Many (group P π1 π2 piece row) 1) (m : Mem (group P π1 π2 piece row)) : Prop :=
  ∃ k sg, Ended g a.1 a.2 k sg m ∧ f = ⟨k.r, ⟨a.1, a.2, high k.t⟩, (out sg).1, 1, le_rfl, fun _ => (out sg).2⟩
variable (g a out S) in
/-- What holds after the adversary's last move. -/
def Ready (o : Output (group P π1 π2 piece row) echo 1) (d : Desk (group P π1 π2 piece row) echo openKem)
    (m : Mem (group P π1 π2 piece row)) : Prop :=
  d.h = some [] ∧ (∀ x ∈ d.passed, (x.1, x.2.1) ∈ d.signed) ∧ (0, S.vouch [] o.f.r) ∈ d.signed ∧ (1, S.vouch [] o.f.r) ∈ d.signed ∧
  o.V = {0, 1} ∧ o.f.r.D = {0, 1} ∧ o.vouches 0 = S.vouch [] o.f.r ∧ o.vouches 1 = S.vouch [] o.f.r ∧ Holds a out g o.f m
set_option maxHeartbeats 1600000 in
theorem play_ready (hB : P ≤ (row 2).B) : On g (fun r => Ready a out g S r.1.1 r.1.2 r.2.1)
    (((coordinator out (a, fun _ => (), fun _ => ())).serve (fun x => (host S False (fun _ => ()) own x).run)
      ⟨none, fun _ => (), fun _ _ => none, ∅, [], []⟩).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)) := by
  rw [coordinator, serve_map, serve_map, on_map]
  refine On.mono (P := fun r => ∃ x, r.1.1 = some x ∧ Ready a out g S x r.1.2 r.2.1) ?_ (by rintro ⟨⟨_, _⟩, _⟩ ⟨x, rfl, h⟩; exact h)
  show Runs g a S own _ _ _ fun x e t => Ready a out g S x e t.1
  refine runs_bind (up_move ?_)
  simp only [mem_singleton, Fin.isValue, Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, not_true_eq_false, not_false_eq_true, and_false,
    true_and, ↓reduceIte, host, under_bind, under_get, under_test, under_three, under_pure, under_modify]
  refine ⟨nofun, under_encaps fun c01 => under_signs (under_encaps fun c02 => under_signs
    (under_encaps fun c12 => under_signs ?_))⟩
  refine runs_bind (up_move ?_)
  simp only [mem_singleton, Fin.isValue, Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, not_false_eq_true, true_and, ↓reduceIte, host,
    under_bind, under_get, under_need, under_test, under_three, under_pure, under_modify]
  refine ⟨_, rfl, ⟨by simp, fun i hi => absurd hi (by simp)⟩, nofun, below' (do_name ?_)⟩
  refine runs_bind (up_move ?_)
  simp only [mem_singleton, mem_insert, Fin.isValue, Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, not_false_eq_true, true_and,
    ↓reduceIte, host, under_bind, under_get, under_need, under_test, under_three, under_pure, under_modify, false_and]
  refine ⟨_, rfl, ⟨by simp, fun i hi j hj _ => ?_⟩, under_passes ⟨nofun, under_decaps (below' (do_name ?_))⟩⟩
  · exact (by decide : ∀ i j : Fin 3, i < 1 → j < 1 → i = j) i j hi hj
  dsimp only
  have used (d : Desk (group P π1 π2 piece row) echo openKem) (h : d.h = some []) (j : d.joined = insert 1 (insert 0 ∅)) (x)
      (u : Used x) : Allowed d x := by
    cases x <;> first | exact u | exact ⟨u.1 ▸ h, j ▸ (by decide : ∀ i ∈ ({0, 1} : Finset (Fin 3)), i ∈ (insert 1 (insert 0 ∅) : Finset (Fin 3))) _ u.2⟩
  refine runs_bind (On.mono (key_run (through g a _ S own Used (used _ rfl rfl)) (fun _ e => e) rfl
    (Post := fun k t => Keyed g a.1 a.2 _ _ Mem.named k t.1 t.2) fun _ _ _ r _ => r) ?_)
  rintro ⟨⟨_, _⟩, m, s⟩ ⟨k, rfl, rfl, r⟩
  refine ⟨k, rfl, ?_⟩
  obtain ⟨e0, d0, k0, o0, v0, i0, w0⟩ := r.vouch.1 0 (first ..)
  obtain ⟨e1, d1, k1, o1, v1, i1, w1⟩ := r.vouch.1 1 one'
  refine runs_bind (up_vouch rfl k0 o0 v0 (runs_bind (up_vouch rfl k1 o1 v1 (runs_bind ?_))))
  refine On.mono (sign_run (through g a _ S own Used (used _ rfl rfl)) (fun _ e => e) rfl hB r
    (Post := fun sg t => Ended g a.1 a.2 k sg t.1) fun _ _ _ d => d.ended r.vouch.2.1 ⟨e1.i, by rw [← w1]; exact .head _⟩) ?_
  rintro ⟨⟨_, _⟩, m', s'⟩ ⟨sg, rfl, rfl, e⟩
  rw [i0, i1, w0, w1]
  refine ⟨sg, rfl, _, rfl, rfl, fun x hx => ?_, .tail _ (.head _), .head _, rfl, r.vouch.2.2, rfl, rfl, k, sg, e, rfl⟩
  obtain rfl := List.mem_singleton.1 hx
  exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem play_front (hB : P ≤ (row 2).B) :
    On g (fun r => r.1.2.1 ∧ (∀ x ∈ r.1.2.2.passed, (x.1, x.2.1) ∈ r.1.2.2.signed) ∧ Holds a out g r.1.1 r.2.1)
    ((front S False (fun _ => ()) own (fun _ => ()) (coordinator out) a).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)) := by
  rw [front, serve_bind', on_bind]
  refine (play_ready hB).mono ?_
  rintro ⟨⟨o, d⟩, s⟩ ⟨hh, so, s0, s1, hV, hD, e0, e1, x⟩
  dsimp only at hh so s0 s1 hV hD e0 e1 x ⊢
  rw [serve_bind', on_bind]
  refine On.mono (P := fun r => ∃ u, r.1.1 = some u ∧ (∀ x ∈ r.1.2.passed, (x.1, x.2.1) ∈ r.1.2.signed) ∧ r.2 = s) ?_ ?_
  · show Under g a (certified S o) d s fun _ e t => (∀ x ∈ e.passed, (x.1, x.2.1) ∈ e.signed) ∧ t = s
    simp only [mem_singleton, mem_insert, true_or, or_true, or_self, Fin.isValue, Fin.reduceEq, ↓reduceIte, certified, under_bind,
      under_get, under_need, under_test, under_three, hV, hD, e0, e1, under_pure]
    refine ⟨_, hh, ⟨subset_rfl, two (show (0 : Fin 3) ≠ 1 by decide)⟩, under_passes (under_passes ⟨fun x hx => ?_, rfl⟩)⟩
    rcases hx with _ | ⟨_, _ | ⟨_, hx⟩⟩
    exacts [s1, s0, so x hx]
  · rintro ⟨⟨_, e⟩, _⟩ ⟨u, rfl, so', rfl⟩
    exact ⟨rfl, so', x⟩
theorem on_run (hB : P ≤ (row 2).B) (E : Many _ 1 × Prop × Desk (group P π1 π2 piece row) echo openKem → Prop → Mem _ → Prop)
    (h : ∀ a y m, y.2.1 → (∀ x ∈ y.2.2.passed, (x.1, x.2.1) ∈ y.2.2.signed) → Holds a out g y.1 m →
      E y (allBy (fv g) a.1 a.2 y.1) m) :
    On g (fun a => a) (sample (unif (Fin 3 → PairKey)) >>= fun own => do
      let a ← sample (unif (Rho × Mat))
      let y ← (front S False (fun _ => ()) own (fun _ => ()) (coordinator out) a).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => E y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2)) := by
  refine (on_bind _ _).2 fun own _ => (on_bind _ _).2 fun a _ => ?_
  refine (on_bind _ _).2 ((play_front hB).mono fun y hp => (on_bind _ _).2 ?_)
  have hF (x) (s P) (u : P (fv g x, s)) : On g P ((real a.2).callH x s) := u
  have k : ∀ s P, P ((fun m _ => E y.1 (allBy (fv g) a.1 a.2 y.1.1) m), s) →
      On g P (readingAll (real a.2) a.2 (fun _ ok _ m _ => E y.1 ok m) a.1 y.1.1 s) :=
    yields_on.bind _ _ _ _ _ _ (yields_on.tests hF y.1.1) (yields_on.bind _ _ _ _ _ _ (yields_on.points hF y.1.1) (yields_on.pure _ _))
  exact k _ _ (h a _ _ hp.1 hp.2.1 hp.2.2)
theorem setupLives : SetupLives := by
  intro S 𝒜
  constructor
  · rw [ends_eq]
    refine sure_on fun g => on_run (g := g) (S := S) (Nat.le_refl 640) (fun y _ m => Certified y m) ?_
    rintro a ⟨_, ok, d⟩ m h1 h2 ⟨k, sg, e, rfl⟩
    exact ⟨h1, h2, e.2.1⟩
  · have e : Setup.chance S 𝒜 = _ := (congrArg Pr (by simp only [each_pure, pure_bind])).trans (ends_eq (S := S) 𝒜 Wins)
    rw [e]
    refine pos_on (g := fun | .inl _ => (0 : Out) | .inr x => x.law.support_nonempty.some) (on_run (S := S) (Nat.le_refl 640) Wins ?_)
    rintro a ⟨_, ok, d⟩ m h1 - ⟨k, sg, ⟨e, -, -, -, hr, -⟩, rfl⟩
    have none : complete m k.r [1] = ∅ := Set.eq_empty_of_forall_notMem fun ct ⟨_, ⟨i, hi⟩, h⟩ => by cases hr _ (h i hi)
    have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 :=
      lt_of_le_of_lt (Finset.sup_le fun i _ => by simp [centred] : _ ≤ 0) (by decide)
    exact ⟨h1, ⟨fun _ => ⟨z, congrArg (take 48) rfl⟩, fun i j _ => Subsingleton.elim i j, e, fun _ => rfl⟩, by
      dsimp only; rw [none]; simp⟩
theorem setupSigns : SetupSigns := by
  intro piece nonce s1 s2 S
  rw [ends_eq]
  refine sure_on fun g => on_run (g := g) (S := S) (Nat.le_refl 2402) (fun y ok m => Certified y m ∧ ok ∧ y.1.m = 1 ∧
    ∃ ct ∈ complete m y.1.r y.1.msg, ∀ i ∈ ct.S, (i, ct) ∈ m.answered) ?_
  rintro a ⟨_, ok, d⟩ m h1 h2 ⟨k, sg, ⟨e, b, -, ⟨ct, c, -, an⟩, -, sg'⟩, rfl⟩
  exact ⟨⟨h1, h2, b⟩, ⟨fun _ => sg' ⟨le_rfl, rfl, s1, s2⟩, fun i j _ => Subsingleton.elim i j, e, fun _ => rfl⟩, rfl, ct, c, an⟩
end Flurry.Wit
