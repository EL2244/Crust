import MoulinUnaided.Proof.EngineWire.RelayPath
import MoulinUnaided.Proof.EngineWitness.EnterRound
/-! # Paths through the channel code -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew)
variable {G : Setup} {Γ : Suite G} {α β γ : Type} (ρ : Rules G) (s : Crs G)

abbrev Fc (G : Setup) := (takes G).face
def Mids (p : Mid (Fc G) β) (a : β) : Prop :=
  ∀ k, Path (R := (later ρ.lay).V) (fun x => x.elim) ((ofCoins p).serve (later ρ.lay).around k) (a, k)
def Go (p : Code (Fc G) Γ β) (h : Parties G) (z : Tosses.State Γ.plan) (a : β) (h' : Parties G) (z' : Tosses.State Γ.plan) : Prop :=
  ∀ k N, Path (oracle Γ ρ.lay) (p.serve (below ρ s (later ρ.lay)) ((h, k), N, z)) (a, (h', k), N, z')
variable {ρ s} {h h' h'' : Parties G} {z z' z'' : Tosses.State Γ.plan}
theorem coins_bind {Q : Type} {R : Q → Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) :
    ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem Mids.bind {p : Mid (Fc G) β} {f : β → Mid (Fc G) γ} {a b} (h : Mids ρ p a) (h' : Mids ρ (f a) b) : Mids ρ (p >>= f) b :=
  fun k => by rw [coins_bind, serve_seq]; exact (h k).bind (h' k)
theorem Mids.pure (a : β) : Mids ρ (pure a) a := fun _ => .ret _
theorem mids_advance {p : PartyProg G β} {r} (h : Hops p r) : Mids ρ (advance false p) r := fun k => by
  induction h with
  | ret a => exact .ret _
  | coin i _ ih => exact .draw i (PMF.mem_support_uniformOfFintype i) ih
  | draw x hx _ ih => exact .draw x hx ih
  | fly m k => exact .ret _
theorem mids_settle {l c a} {p : Steps G (Kept G)} {r} (h : Hops p.run r) (hr : r ≠ .inl none) : ∃ y,
    y.1 = (sentOf r).body ∧ Mids ρ (World.settle (real ρ s) ⟨l, [], [], []⟩ c a p) (some y, ⟨l.set c (landed a r), tagged a r, [], []⟩) := by
  have ha : Mids ρ (advance (decide a.Leads && (real (F := Fc G) ρ s).exact c) p.run) r := by
    rw [show (real (F := Fc G) ρ s).exact c = false from rfl, Bool.and_false]; exact mids_advance h
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ⟨({}, 0), rfl, ha.bind ?_⟩
    dsimp only
    rw [if_neg (show ¬ (real (F := Fc G) ρ s).stops a kept from id)]
    exact .pure _
  · exact ⟨_, rfl, ha.bind (by simpa only [List.append_nil, tagged, landed] using Mids.pure _)⟩
theorem Go.pure (a : β) : Go ρ s (pure a) h z a h z := fun _ _ => .ret _
theorem Go.bind {p : Code (Fc G) Γ β} {f : β → Code (Fc G) Γ γ} {a b} (g : Go ρ s p h z a h' z') (g' : Go ρ s (f a) h' z' b h'' z'') :
    Go ρ s (p >>= f) h z b h'' z'' := fun k N => by rw [serve_seq]; exact (g k N).bind (g' k N)
theorem Go.map {p : Code (Fc G) Γ β} (f : β → γ) {a} (g : Go ρ s p h z a h' z') : Go ρ s (f <$> p) h z (f a) h' z' := g.bind (.pure _)
theorem Go.mapM {ι : Type} {f : ι → Code (Fc G) Γ β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, Go ρ s (f x) h z (v x) h z) →
    Go ρ s (l.mapM f) h z (l.map v) h z
  | [], _ => .pure _
  | x :: l, g => by
    rw [List.mapM_cons]
    exact (g x (by simp)).bind ((Go.mapM l fun y m => g y (by simp [m])).bind (.pure _))
theorem Go.ite {c : Prop} [Decidable c] {p q : Code (Fc G) Γ β} {f : β → Code (Fc G) Γ γ} {a b}
    (g : Go ρ s (if c then p else q) h z a h' z') (g' : Go ρ s (f a) h' z' b h'' z'') :
    Go ρ s (if c then p >>= f else q >>= f) h z b h'' z'' := by split_ifs at g ⊢ <;> exact g.bind g'
theorem go_op {x : Op (Fc G)} {a} (g : Mids ρ (parties ρ s x h) (a, h')) : Go ρ s (op (Γ := Γ) x) h z a h' z := fun k N =>
  Path.bind (a := (a, (h', k), N, z)) (((g k).via fun x => x.elim).map fun r => (r.1.1, (r.1.2, r.2), N, z)) (.ret _)
theorem go_prim {x : Prim Γ} {a} (g : ∀ N, Path (fun y => flatStream Γ y.2) (primitives x (N, z)) (a, N, z')) :
    Go ρ s (prim x) h z a h z' := fun k N =>
  Path.bind (a := (a, (h, k), N, z')) (((g N).via (g' := oracle Γ ρ.lay) (h := fun y => .ask (.inr y) .ret)
    fun _ => .ask (.ret _)).map fun r : x.Ans × Named Γ × Tosses.State Γ.plan => (r.1, (h, k), r.2)) (.ret _)
theorem path_stream {N : Named Γ} {i j y} (hj : j ∉ G.C) : Path (fun y => flatStream Γ y.2) (stream N i j y) (flatStream Γ y) := by
  rw [stream, if_neg hj]; exact .ask (.ret _)
theorem go_toss {x : Tosses.Call Γ.plan} {a} (m : (a, z') ∈ (Tosses.host true x z).support) : Go ρ s (prim (.toss x)) h z a h z' :=
  go_prim fun N => (Path.sample m).map fun r => (r.1, N, r.2)
def view' (h : Parties G) := h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
theorem go_look : Go ρ s (op (Γ := Γ) .look) h z (view' h) h z := go_op (.pure _)

/-! ## Messages -/
def echoOf : Stop G (Option (Kept G)) → Option Echo | .inl _ => some .final | .inr (m, _) => m.echo
variable (Γ) in
/-- What party `j` sends at the digest `d`, with the listed entry `x`. -/
def expected (d : Digest G) (j : Party G) (r : Stop G (Option (Kept G))) (x : List ℕ) : Message Γ := match echoOf r with
  | none => ⟨(sentOf r).body, x, [], []⟩
  | some e => ⟨(sentOf r).body, x, (((d.1.old ∪ d.1.new).erase j).sort (· ≤ ·)).map fun i => (flatStream Γ (.inl (e, j, i, between j i d, x))).1,
      if e = .one then ((d.1.new.erase j).sort (· ≤ ·)).map fun i : Party G => (sentOf r).dealing i + (flatStream Γ (.inr (nameOf d, j, i))).2 else []⟩
theorem entryFor_map {S : Finset (Party G)} {j i} (hi : i ∈ S.erase j) (f : Party G → β) (d) :
    entryFor S j i (((S.erase j).sort (· ≤ ·)).map f) d = f i := by
  have := List.idxOf_lt_length_iff.2 ((mem_sort (· ≤ ·)).2 hi)
  rw [entryFor, List.getD, List.getElem?_map, List.getElem?_eq_getElem this, List.getElem_idxOf]; rfl
variable {P : Echo → Coins G × Coin → Prop} {d : Digest G} {i : Party G}
theorem go_tested {e x tags} (hC : ∀ j ∈ e.senders d.1, j ∉ G.C)
    (ht : ∀ j ∈ (e.senders d.1).erase i, tags j = (flatStream Γ (.inl (e, j, i, between j i d, x j))).1) :
    Go ρ s (tested i e d x tags) h z True h z := by
  have := (Go.mapM (ρ := ρ) (s := s) (h := h) (z := z) (f := fun j => prim (.test e j i d (x j) (tags j))) (v := fun _ => True)
    (((e.senders d.1).erase i).sort (· ≤ ·)) fun j hj => go_prim fun N => by
      have hj := (mem_sort _).1 hj
      have := (path_stream (N := N) (i := i) (y := .inl (e, j, i, between j i d, x j)) (hC j (mem_of_mem_erase hj))).map (·.1 = tags j, N, z)
      rwa [show ((flatStream Γ (.inl (e, j, i, between j i d, x j))).1 = tags j) = True from eq_true (ht j hj).symm] at this).map (∀ ok ∈ ·, ok)
  rwa [show (∀ ok ∈ List.map (fun _ => True) _, ok) = True from eq_true (by simp)] at this
theorem go_emit (hz : Flat z P) (hC : ∀ j ∈ d.1.old ∪ d.1.new, j ∉ G.C) (ho : i ∈ d.1.old) {r : Stop G (Option (Kept G))} {y}
    (hy : ∀ j, echoOf r = some .one → y j = (sentOf r).dealing (some j)) : ∃ x, (echoOf r = some .final → x = []) ∧
    Go ρ s (emit i d ⟨(sentOf r).body, echoOf r, y⟩) h z (expected Γ d i r x) h z := by
  unfold emit expected
  rcases e : echoOf r with _ | e'
  · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨x, hx, g⟩ : ∃ x, (e' = .final → x = []) ∧ Go ρ s (if e' ≠ .final ∧ i ∈ e'.pieces d.1 then
      ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e') i (view e' d))) else pure []) h z x h z := by
    split_ifs with q
    · obtain ⟨o, m⟩ := hz.reveal (nameOf d, e') i (view e' d)
      exact ⟨_, fun c => absurd c q.1, (go_toss m).map _⟩
    · exact ⟨[], fun _ => rfl, .pure _⟩
  refine ⟨x, fun c => hx (Option.some.inj c), Go.ite g (Go.bind (Go.mapM _ fun j hj => go_prim fun N =>
    (path_stream (hC j (mem_of_mem_erase ((mem_sort _).1 hj)))).map (·.1, N, z)) (Go.ite ?_ (.pure _)))⟩
  by_cases q : e' = .one
  · rw [if_pos ⟨q, ho⟩, if_pos q]
    refine Go.mapM _ fun j hj => go_prim fun N => ?_
    rw [← hy j (q ▸ e)]
    exact (path_stream (hC j (mem_union_right _ (mem_of_mem_erase ((mem_sort _).1 hj))))).map (y j + ·.2, N, z)
  · rw [if_neg fun c => q c.1, if_neg q]; exact .pure _
theorem go_hear (hz : Flat z P) (hC : ∀ j ∈ d.1.old ∪ d.1.new, j ∉ G.C) (ho : i ∈ d.1.old) (hn : i ∈ d.1.new) {r : Common G} {tags sum e}
    (m : Party G → Dealt) (v) (ht : ∀ e' ∈ e, ∀ j ∈ (e'.senders d.1).erase i, tags j = (flatStream Γ (.inl (e', j, i, between j i d, r.aux j))).1)
    (hs : e = some .one → sum = ∑ j ∈ d.1.old.erase i, (m j + (flatStream Γ (.inr (nameOf d, j, i))).2))
    (hl : ∀ e', ∀ j ∈ d.1.old ∪ d.1.new, (Γ.plan.list (nameOf d, e') (view e' d) j).1 = 0) (hv : ∀ e' ∈ e, (∀ v', P e' v' → v' = v) ∧ P e' v) :
    ∃ v' y z', (e ≠ none → v'.1 = v) ∧ (e = some .one → y = ∑ j ∈ d.1.old.erase i, m j) ∧ Flat z' P ∧
      Go ρ s (hear i d r sum tags e) h z (some (v', y)) h z' := by
  rcases e with _ | e
  · exact ⟨_, _, z, fun c => absurd rfl c, nofun, hz, .pure _⟩
  obtain ⟨u, z', m1, hz'⟩ := hz.read (nameOf d, e) (view e d) (fun j => (((r.aux j).headD 0 : ℕ) : Piece)) (fun j hj => hl e j (by
    change j ∈ holders _ at hj
    unfold holders at hj; split_ifs at hj
    · cases e <;> first | exact mem_union_left _ hj | exact mem_union_right _ hj
    · cases hj)) v (hv e rfl).1 (hv e rfl).2
  have sub : ∀ j ∈ e.senders d.1, j ∉ G.C := fun j hj => hC j (by cases e <;> simp_all [Echo.senders])
  refine ⟨(v, u), if e = .one then ∑ j ∈ d.1.old.erase i, m j else 0, z', fun _ => rfl, fun c => if_pos (Option.some.inj c), hz',
    Go.bind (go_tested sub (ht e rfl)) ?_⟩
  rw [if_pos trivial]
  refine Go.ite (a := some (v, u)) (by rw [if_pos (.inr ho)]; exact go_toss m1) (Go.ite ?_ (.pure _))
  by_cases q : e = .one
  · rw [if_pos ⟨q, hn⟩, if_pos q]
    refine go_prim fun N => ?_
    have := (Path.mapM (g := fun y => flatStream Γ y.2) (f := fun j => (·.2) <$> stream N i j (.inr (nameOf d, j, i)))
      (v := fun j => (flatStream Γ (.inr (nameOf d, j, i))).2) ((d.1.old.erase i).sort (· ≤ ·)) fun j hj =>
        (path_stream (hC j (mem_union_left _ (mem_of_mem_erase ((mem_sort _).1 hj))))).map _).map fun l => (sum - l.sum, N, z')
    rwa [hs (q ▸ rfl), ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset, sum_add_distrib, add_sub_cancel_right, ← sum_add_distrib,
      ← hs (q ▸ rfl)] at this
  · rw [if_neg fun c => q c.1, if_neg q]; exact .pure _
end MoulinUnaided.EngineWire.Witness
