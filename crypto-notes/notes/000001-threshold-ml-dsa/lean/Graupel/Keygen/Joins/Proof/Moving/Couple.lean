import Graupel.Keygen.Joins.Proof.Moving.Eager
import Graupel.Keygen.Joins.Proof.Moving.Links
/-! # Resharing under one ML-KEM key: no step reads a table or a decapsulation key of a host -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Sender Exchanged Drawn Kept offering joint hosting under_answer under_last relabeled)
open MoulinUnaided.KeyChain (publicSide)
open AfterKeygen (Rings machines)
open IdealKeygen (fill)
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {C : Finset (Seat L)} {R : ℕ}
  {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin (L.n 0)}
  {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key} {F : Prims E L kem.CT} {c : Count}
  {win : Win E L (shown C J party G) α} {out : α → α}

/-! ## Goals -/
section
variable {kem : Kem} {F : Prims E L kem.CT} (ek : Seat L → kem.EK) (v : Log (scheme F))
def listing : Log (scheme F) := ⟨(v.pub.1, ek), v.events⟩
omit [AddCommGroup Key] in
theorem line_listing : (model F).Reach (listing ek v) = (model F).Reach v ∧ (model F).Line (listing ek v) = (model F).Line v := by
  constructor <;> funext b h₀ h <;> refine propext ⟨fun m => ?_, fun m => ?_⟩
  iterate 2
    induction m with
    | first => exact .first
    | next _ a ih => exact .next ih a
  iterate 2
    induction m with
    | first => exact .first
    | next _ a n k ih => exact .next ih a n k
omit [AddCommGroup Key] in
theorem protects_listing : (model F).Protects (listing ek v) = (model F).Protects v := by
  funext b h
  simp only [Model.Protects, (line_listing ek v).1]; rfl
/-- The goal reads no encapsulation key. -/
def Keyless (win : Win E L kem α) : Prop := ∀ (F : Prims E L kem.CT) l a ek v, win F l a (listing ek v) = win F l a v
omit [AddCommGroup Key] in
theorem keyless_plain : Keyless (plainGoal (E := E) (L := L) (kem := kem)) := fun F l a ek v => by
  have : Release.Unsigned F l (listing ek v) a = Release.Unsigned F l v a := by
    simp only [Release.Unsigned, Model.New, (line_listing ek v).2]; rfl
  simp only [plainGoal, Model.valid, protects_listing, this]; rfl
omit [AddCommGroup Key] in
theorem keyless_points : Keyless (pointGoal (E := E) (L := L) (kem := kem)) := fun F l ⟨h, msg, S⟩ ek v => by
  have : picked l (listing ek v) h msg = picked l v h msg := by
    unfold picked; rw [(line_listing ek v).2]; rfl
  simp only [pointGoal, this, protects_listing]; rfl
omit [AddCommGroup Key] in
theorem map_leaves {Q γ δ : Type} {RQ : Q → Type} {P : γ → Prop} {p : Prog Q RQ γ} (h : Leaves P p) {f g : γ → δ} (e : ∀ a, P a → f a = g a) :
    f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (e a h)
  | draw _ _ ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask _ _ ih => exact congrArg _ (funext fun b => ih b (h b))
end

/-! ## Boards -/
variable (x₀ : Fin σ.U → kem.EK × kem.DK) (cap : Fin σ.n → kem.CT × Key) (k : Rings L (shown C J party G))
abbrev leftKeys := placed (fun j => (x₀ j).1) k
abbrev rightKeys := merged C J party G x₀ k
omit [AddCommGroup Key] in
theorem same_keys (s) : ((leftKeys x₀ k).1 s).1 = ((rightKeys x₀ k).1 s).1 := by
  simp only [placed, merged]; split_ifs <;> rfl
omit [AddCommGroup Key] in
theorem same_ring (s) : k.2 s = rekeyed (kem := shown C J party G) (k.2 s).dk ((rightKeys x₀ k).2 s) := by
  simp only [merged]; split_ifs <;> rfl
omit [AddCommGroup Key] in
theorem same_machines : machines (kem := shown C J party G) F (leftKeys x₀ k).1 = machines (kem := shown C J party G) F (rightKeys x₀ k).1 := by
  funext t n y s
  simp only [AfterKeygen.machines, cores, roster, same_keys]
omit [AddCommGroup Key] in
theorem same_answer (i) : answer (kem := shown C J party G) F (leftKeys x₀ k).1 i = answer (kem := shown C J party G) F (rightKeys x₀ k).1 i := by
  funext y g
  rcases y with _ | _ | y
  iterate 2 rfl
  cases y <;> first | rfl | simp only [answer, Ring.answer, same_keys]
/-- The board with the keys of the left game. -/
def blank (b : Plate C J party G F) : Plate C J party G F := { b with
  rings := leftKeys x₀ k
  g := ⟨listing (leftKeys x₀ k).1 b.g.log, fun s => ((b.g.state s).1, rekeyed (kem := shown C J party G) (k.2 s).dk (b.g.state s).2.1,
    (leftKeys x₀ k).1), ()⟩ }
def True' (b : Plate C J party G F) : Prop :=
  b.rings = rightKeys x₀ k ∧ ∀ s, (b.g.state s).2.1.dk = ((rightKeys x₀ k).2 s).dk ∧ (b.g.state s).2.2 = (rightKeys x₀ k).1
omit [AddCommGroup Key] in
theorem blank_first : Board.first (kem := shown C J party G) F C (leftKeys x₀ k) = blank x₀ k (Board.first (kem := shown C J party G) F C (rightKeys x₀ k)) ∧
    True' (F := F) x₀ k (Board.first (kem := shown C J party G) F C (rightKeys x₀ k)) := by
  refine ⟨?_, rfl, fun _ => ⟨rfl, rfl⟩⟩
  simp only [Board.first, blank, listing, same_machines, ← same_ring]; rfl
variable {x₀ k}
section
variable {b : Plate C J party G F} {m : Seat L} {r : ℕ} {x : Command (types L (shown C J party G).EK) ⊕ Input ⊕ Msg kem.CT}
omit [AddCommGroup Key] in
theorem mover_idle (go : ¬ Runs b.stored m) : (mover C J party G F c win out).answer (.inl (m, r, x)) b = pure (none, b) := if_neg go
omit [AddCommGroup Key] in
theorem mover_no (go : Runs b.stored m) (ok : ¬ Allowed (kem := shown C J party G) F b.g.log m r x) :
    (mover C J party G F c win out).answer (.inl (m, r, x)) b = pure (none, put (kem := shown C J party G) (C := C) c b m r x none b.g) :=
  (if_pos go).trans ((congrArg _ ((answer_step (kem := shown C J party G) b.g m r x).trans (if_neg ok))).trans rfl)
omit [AddCommGroup Key] in
theorem mover_run (go : Runs b.stored m) (ok : Allowed (kem := shown C J party G) F b.g.log m r x) :
    (mover C J party G F c win out).answer (.inl (m, r, x)) b = sample (PMF.pure ()) >>= fun _ => (fun y => (some y.1,
      put (kem := shown C J party G) (C := C) c b m r x (some y.1) ⟨b.g.log.add (.step m r x y.1.1 y.1.2), update b.g.state m y.2, b.g.shared⟩)) <$>
        running (kem := shown C J party G) F r x (b.g.state m) :=
  (if_pos go).trans ((congrArg _ ((answer_step (kem := shown C J party G) b.g m r x).trans (if_pos ok))).trans
    ((_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..)))
end
omit [AddCommGroup Key] in
theorem mover_state (b : Plate C J party G F) (y s) : ((mover C J party G F c win out).store y b).g.state s = if s = (0, y.secrets.id) then
    (machines (kem := shown C J party G) F b.rings.1 y.secrets.table (F.hash (AfterKeygen.title (some (J.late.digest y.origin)) y.secrets.table))
      (fun _ => y.secrets.share) s, { b.rings.2 s with held := y.secrets.keys }, b.rings.1)
    else if b.stored = ∅ then (machines (kem := shown C J party G) F b.rings.1 y.secrets.table 0 0 s, b.rings.2 s, b.rings.1) else b.g.state s := rfl
omit [AddCommGroup Key] in
theorem blank_store {b : Plate C J party G F} (t : True' x₀ k b) (y) : (mover C J party G F c win out).store y (blank x₀ k b) =
    blank x₀ k ((mover C J party G F c win out).store y b) ∧ True' x₀ k ((mover C J party G F c win out).store y b) := by
  obtain ⟨e, u⟩ := t
  refine ⟨?_, e, fun s => ?_⟩
  · refine congrArg (fun v => { blank x₀ k ((mover C J party G F c win out).store y b) with g.state := v }) (funext fun s => ?_ :
      ((mover C J party G F c win out).store y (blank x₀ k b)).g.state = (blank x₀ k ((mover C J party G F c win out).store y b)).g.state)
    show _ = ((((mover C J party G F c win out).store y b).g.state s).1, rekeyed (kem := shown C J party G) (k.2 s).dk
      (((mover C J party G F c win out).store y b).g.state s).2.1, (leftKeys x₀ k).1)
    rw [mover_state, mover_state, e, show (blank x₀ k b).rings = leftKeys x₀ k from rfl, show (blank x₀ k b).stored = b.stored from rfl,
      same_machines]
    by_cases own : s = (0, y.secrets.id)
    · erw [if_pos own, if_pos own]
      exact congrArg (fun g : Ring (shown C J party G) => (_, { g with held := y.secrets.keys }, _)) (same_ring x₀ k s)
    by_cases first : b.stored = ∅
    · erw [if_neg own, if_neg own, if_pos first, if_pos first]
      exact Prod.ext rfl (Prod.ext (same_ring x₀ k s) rfl)
    · erw [if_neg own, if_neg own, if_neg first, if_neg first]; rfl
  · rw [mover_state, e]
    by_cases own : s = (0, y.secrets.id)
    · erw [if_pos own]; exact ⟨rfl, rfl⟩
    by_cases first : b.stored = ∅
    · erw [if_neg own, if_pos first]; exact ⟨rfl, rfl⟩
    · erw [if_neg own, if_neg first]; exact u s
omit [AddCommGroup Key] in
theorem run_keys (r x) (z : Core E L) (g : Ring (shown C J party G)) : running (kem := shown C J party G) F r x (z, g, (leftKeys x₀ k).1) =
    (fun y => (y.1, y.2.1, y.2.2.1, (leftKeys x₀ k).1)) <$> running (kem := shown C J party G) F r x (z, g, (rightKeys x₀ k).1) := by
  simp only [running, same_answer, Functor.map_map]
omit [AddCommGroup Key] in
theorem step_blank {b : Plate C J party G F} (t : True' x₀ k b) (m r x) :
    (mover C J party G F c win out).answer (.inl (m, r, x)) (relinked (x₀, cap) (blank x₀ k b) m r x) =
      (fun y => (y.1, blank x₀ k y.2)) <$> (mover C J party G F c win out).answer (.inl (m, r, x)) b ∧
    Leaves (fun y => True' x₀ k y.2) ((mover C J party G F c win out).answer (.inl (m, r, x)) b) := by
  obtain ⟨one, two, three⟩ := links E L (shown C J party G) F (b.g.state m) r x
  obtain ⟨dk, ek⟩ := t.2 m
  by_cases go : Runs b.stored m
  swap
  · rw [relinked, dif_neg fun h => go h.2.1]
    rw [mover_idle go, mover_idle (b := blank x₀ k b) go]
    exact ⟨rfl, t⟩
  by_cases ok : Allowed (kem := shown C J party G) F b.g.log m r x
  swap
  · rw [relinked, dif_neg fun h => ok h.2.2]
    rw [mover_no go ok, mover_no (b := blank x₀ k b) go ok]
    exact ⟨rfl, t⟩
  have keep : Leaves (fun y => True' x₀ k y.2) ((mover C J party G F c win out).answer (.inl (m, r, x)) b) := by
    rw [mover_run go ok]
    refine fun _ => then_map three fun y u => ⟨t.1, fun s => ?_⟩
    show (update b.g.state m y.2 s).2.1.dk = _ ∧ (update b.g.state m y.2 s).2.2 = _
    rcases eq_or_ne s m with rfl | ne
    · erw [update_self]; exact ⟨u.1.trans dk, u.2.trans ek⟩
    · erw [update_of_ne ne]; exact t.2 s
  refine ⟨?_, keep⟩
  have main (b' : Plate C J party G F) (g : Ring (shown C J party G)) (e : b' = { blank x₀ k b with
        g.state := update (blank x₀ k b).g.state m ((b.g.state m).1, g, (leftKeys x₀ k).1) })
      (run : running (kem := shown C J party G) F r x ((b.g.state m).1, g, (rightKeys x₀ k).1) =
        (fun y => (y.1, y.2.1, rekeyed (kem := shown C J party G) (k.2 m).dk y.2.2.1, y.2.2.2)) <$>
          running (kem := shown C J party G) F r x (b.g.state m)) :
      (mover C J party G F c win out).answer (.inl (m, r, x)) b' =
        (fun y => (y.1, blank x₀ k y.2)) <$> (mover C J party G F c win out).answer (.inl (m, r, x)) b := by
    subst e
    have core : (fun s => (update (blank x₀ k b).g.state m ((b.g.state m).1, g, (leftKeys x₀ k).1) s).1) = fun s => (b.g.state s).1 := by
      funext s
      rcases eq_or_ne s m with rfl | ne
      · erw [update_self]
      · erw [update_of_ne ne]; rfl
    rw [mover_run go ok]
    refine Eq.trans (mover_run ?_ ?_) ?_
    · exact go
    · exact ok
    refine Eq.trans (bind_congr fun _ => ?_) (_root_.map_bind ..).symm
    simp only [put]
    erw [core, update_self, run_keys, run]
    simp only [Functor.map_map]
    refine Eq.trans (congrArg (· <$> running (kem := shown C J party G) F r x (b.g.state m)) (funext fun y => ?_)) (Functor.map_map ..).symm
    let v := put (kem := shown C J party G) (C := C) c b m r x (some y.1) ⟨b.g.log.add (.step m r x y.1.1 y.1.2), update b.g.state m y.2, b.g.shared⟩
    refine congrArg (fun s => (some y.1, { blank x₀ k v with g.state := s })) (funext fun s => ?_ : _ = (blank x₀ k v).g.state)
    show _ = ((update b.g.state m y.2 s).1, rekeyed (kem := shown C J party G) (k.2 s).dk (update b.g.state m y.2 s).2.1, (leftKeys x₀ k).1)
    rcases eq_or_ne s m with rfl | ne
    · erw [update_self, update_self]
    · erw [update_of_ne ne, update_of_ne ne, update_of_ne ne]; rfl
  by_cases host : ∃ u, m = seat party u
  · refine main _ _ (dif_pos ⟨host, go, ok⟩) ?_
    have d : (x₀ host.choose).2 = (b.g.state m).2.1.dk := by rw [dk]; simp only [merged, dif_pos host]; rfl
    rw [← ek]
    exact (two _ _).trans (congrArg _ (d ▸ one))
  · have d : (k.2 m).dk = (b.g.state m).2.1.dk := by rw [dk]; simp only [merged, dif_neg host]
    refine main _ (rekeyed (kem := shown C J party G) (k.2 m).dk (b.g.state m).2.1) ((dif_neg fun h => host h.1).trans ?_) ?_
    · exact congrArg (fun s => { blank x₀ k b with g.state := s }) (update_eq_self m (blank x₀ k b).g.state).symm
    · rw [← ek, d]
      exact (id_map _).symm.trans (map_leaves three fun y u => by rw [← u.1]; rfl)
end Graupel.Reshare.Joins.Moving
