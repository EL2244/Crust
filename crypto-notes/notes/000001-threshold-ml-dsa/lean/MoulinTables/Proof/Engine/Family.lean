import MoulinTables.Statement.Engine.Family
import MoulinTables.Proof.Engine.Whole
import SeedEngine.OnFamily.Alike

/-! # From one family to all sets -/
noncomputable section
namespace MoulinTables.Run.Family
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog SeedEngine.OnFamily.Proof
open MoulinCores.Run (total drawn const times lin quad squared)
open MoulinCores.Run.Swap (lift pr_same)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- Streams that differ in `υ` alone, and have the same scaled pieces. -/
def Near (a b : F.Sources × F.Values) : Prop :=
  a = ({ b.1 with round := a.1.round }, b.2) ∧ ∀ i, scaled (a.1.mask i, a.1.round i) = scaled (b.1.mask i, b.1.round i)
/-- The wire reads such streams alike, and gives zero on zeros. -/
def Fine {k : Kind p.Party F.R.Slot} (w : (F.setting C C').Wire k) : Prop :=
  Blind (G := F.setting C C') Near w ∧ ∀ U x e, w.piece U nought x e = 0
def FineForm {k : Kind p.Party F.R.Slot} (φ : (F.setting C C').Form k) : Prop := (∀ t ∈ φ.prods, Fine t.1 ∧ Fine t.2) ∧ ∀ w ∈ φ.lin, Fine w

section Wires
variable {k k' : Kind p.Party F.R.Slot} {w w' : (F.setting C C').Wire k}
theorem Fine.add (h : Fine w) (h' : Fine w') : Fine (w.add w') :=
  ⟨fun U a b x e r => congrArg₂ (· + ·) (h.1 U a b x e r) (h'.1 U a b x e r), fun U x e => (congrArg₂ (· + ·) (h.2 U x e) (h'.2 U x e)).trans (add_zero _)⟩
theorem Fine.map (h : Fine w) (m) : Fine (k := k') (w.map m) :=
  ⟨fun U a b x e r => congrArg (m e).map (h.1 U a b x e r), fun U x e => (congrArg (m e).map (h.2 U x e)).trans (map_zero _)⟩
theorem public_fine (s c) : Fine (C := C) (C' := C') (k := k) (.public' s c) := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem total_fine (s) {ws : List ((F.setting C C').Wire k)} (h : ∀ w ∈ ws, Fine w) : Fine (total (G := F.setting C C') s ws) := by
  induction ws with
  | nil => exact public_fine ..
  | cons w l ih => exact (h w List.mem_cons_self).add (ih fun v m => h v (List.mem_cons_of_mem _ m))
theorem family_fine (s T) {g : F.Sources × F.Values → k.W} (a : ∀ a b, Near a b → g a = g b) (z : (g nought : k.P) = 0) :
    Fine (C := C) (C' := C') (.family s T g) :=
  ⟨fun U x y _ _ r => by simp only [Wire.family, Wire.seeds, a x y r], fun U _ _ => by
    simp only [Wire.family, Wire.seeds]; split_ifs; exacts [z, rfl]⟩
theorem lin_fine {Pub V : Type} (s l) (π : F.Values → Pub) {v : V → F.Line C C' .bit} (h : ∀ i, Fine (v i)) :
    Fine (lin (G := F.setting C C') s l π v) :=
  total_fine _ (List.forall_mem_cons.2 ⟨public_fine .., List.forall_mem_map.2 fun t _ => (h t.1).map _⟩)
theorem quad_fine {Pub V : Type} (s φ) (π : F.Values → Pub) {v : V → F.Line C C' .bit} (h : ∀ i, Fine (v i)) :
    FineForm (quad (G := F.setting C C') s φ π v) :=
  ⟨List.forall_mem_map.2 fun _ _ => ⟨lin_fine _ _ _ h, lin_fine _ _ _ h⟩, List.forall_mem_singleton.2 (lin_fine _ _ _ h)⟩
end Wires

theorem up_zero (s : Sort' p) : (F.kind s).up 0 = 0 := by cases s <;> simp [Frame.bits, Frame.modP]
theorem draw_fine (s k) {g : F.Sources → (F.kind k).V} (a : ∀ t υ, g { t with round := υ } = g t) (z : g nought.1 = 0) : Fine (draw (C := C) (C' := C') s k g) :=
  family_fine _ _ (fun x y r => congrArg _ ((congrArg (g ·.1) r.1).trans (a _ _))) ((congrArg _ z).trans (up_zero k))
theorem owned_fine (s k l) {g : F.Sources → (F.kind k).V} (a : ∀ t υ, g { t with round := υ } = g t) (z : g nought.1 = 0) : Fine (owned (C := C) (C' := C') s k l g) :=
  family_fine _ _ (fun x y r => congrArg _ ((congrArg (g ·.1) r.1).trans (a _ _))) ((congrArg _ z).trans (up_zero k))
theorem held_fine (x : F.Spot) : Fine (held (C := C) (C' := C') x) :=
  (family_fine _ _ (fun x y r => by rw [r.1]) (up_zero _)).add (public_fine ..)
theorem root_fine (r : F.Root) : Fine (rootWire (C := C) (C' := C') r) := draw_fine _ _ (by exact fun _ _ => rfl) (by exact rfl)
theorem parity_fine (r : F.Root) : Fine (parityWire (C := C) (C' := C') r) := draw_fine _ _ (fun _ _ => rfl) (by simp [nought, parity])
theorem up_fine (r : F.Root) : Fine (upWire (C := C) (C' := C') r) := ((root_fine r).add (public_fine ..)).map _
theorem bit_fine (l : F.Lifted) : Fine (bitWire (C := C) (C' := C') l) := (public_fine ..).add ((up_fine _).map _)
theorem nonce_fine (a n c) (i : Entry) : Fine (nonceWire (F := F) (C := C) (C' := C') a n c i) := by
  cases i <;> exact total_fine _ (List.forall_mem_cons.2 ⟨(up_fine _).map _, List.forall_mem_map.2 fun _ _ => (bit_fine _).map _⟩)
theorem wide_fine (a i v) : Fine (wideWire (F := F) (C := C) (C' := C') a i v) := by
  rcases v with (_ | _) | _; exacts [parity_fine _, by dsimp only [wideWire, narrowWire, tossWire]; apply draw_fine <;> intros <;> rfl, held_fine _]
theorem narrow_fine (a i v) : Fine (narrowWire (F := F) (C := C) (C' := C') a i v) := by
  rcases v with (_ | _) | _; exacts [parity_fine _, by dsimp only [wideWire, narrowWire, tossWire]; apply draw_fine <;> intros <;> rfl, held_fine _]
theorem toss_fine (a v) : Fine (tossWire (F := F) (C := C) (C' := C') a v) := by
  rcases v with _ | _; exacts [by dsimp only [wideWire, narrowWire, tossWire]; apply draw_fine <;> intros <;> rfl, held_fine _]
theorem cells_fine (a v) : Fine (cellsWire (F := F) (C := C) (C' := C') a v) := by
  rcases v with (_ | _) | _; exacts [parity_fine _, lin_fine _ _ _ (toss_fine a), held_fine _]
theorem lifted_fine (l : F.Lifted) : FineForm (liftedForm (C := C) (C' := C') l) := by
  cases l; exacts [quad_fine _ _ _ (wide_fine _ _), quad_fine _ _ _ (narrow_fine _ _), quad_fine _ _ _ (toss_fine _)]
theorem cover_fine (a c) : FineForm (coverForm (F := F) (C := C) (C' := C') a c) := by
  have last (l) : Fine (Wire.last (G := F.setting C C') (.ring 16) l) := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i _ => ⟨(last _).map _, nonce_fine a 16 1 (.inl i)⟩,
    List.forall_mem_map.2 fun i _ => ⟨(last _).map _, nonce_fine a 16 1 (.inr i)⟩⟩, List.forall_mem_singleton.2 ((draw_fine _ _ (by exact fun _ _ => rfl) (by exact rfl)).map _)⟩
theorem difference_fine (a) : FineForm (differenceForm (F := F) (C := C) (C' := C') a) :=
  ⟨nofun, List.forall_mem_cons.2 ⟨family_fine _ _ (fun x y r => by simp only [r.2]) (by simp [MoulinCores.Run.val, nought, scaled]),
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => (up_fine _).map _, List.forall_mem_map.2 fun _ _ => (bit_fine _).map _⟩⟩⟩

variable (o : F.Order) (L : F.Layout C C')
theorem role_fine (x : F.Spot) : o.role L x = .idle ∨ ∃ S φ, FineForm φ ∧ (o.role L x = .kept S φ ∨ ∃ how, o.role L x = .opened S φ how) := by
  by_cases h : o.Has x.item
  swap
  · exact .inl (if_neg h)
  refine .inr ?_
  cases x with
  | square r => exact ⟨_, squared (rootWire r), ⟨List.forall_mem_singleton.2 ⟨root_fine r, root_fine r⟩, List.forall_mem_singleton.2 (root_fine r)⟩, .inr ⟨_, if_pos h⟩⟩
  | wide => exact ⟨_, _, quad_fine _ _ _ (wide_fine _ _), .inl (if_pos h)⟩
  | narrow => exact ⟨_, _, quad_fine _ _ _ (narrow_fine _ _), .inl (if_pos h)⟩
  | toss => exact ⟨_, _, quad_fine _ _ _ (toss_fine _), .inl (if_pos h)⟩
  | cells => exact ⟨_, _, quad_fine _ _ _ (cells_fine _), .inl (if_pos h)⟩
  | lifted l => exact ⟨_, ⟨(liftedForm l).prods, parityWire (.mask l) :: (liftedForm l).lin⟩, ⟨(lifted_fine l).1, List.forall_mem_cons.2 ⟨parity_fine _, (lifted_fine l).2⟩⟩, .inr ⟨_, if_pos h⟩⟩
  | cover => exact ⟨_, _, cover_fine .., .inr ⟨_, if_pos h⟩⟩
  | difference => exact ⟨_, _, difference_fine _, .inr ⟨_, if_pos h⟩⟩

theorem out_fine (s n u) (h : o.out (C := C) (C' := C') s n = some u) : Fine u.wire := by
  have d {s k} {g : F.Sources → (F.kind k).V} := draw_fine (C := C) (C' := C') s k (g := g)
  cases s with
  | wide =>
    obtain ⟨a, _ | c⟩ := n <;> simp only [Order.out] at h <;> split_ifs at h <;> cases h
    exacts [(d (by exact fun _ _ => rfl) (by exact rfl)).add (public_fine ..), (d (fun _ _ => rfl) (by simp [nought, up])).add (public_fine ..)]
  | guard =>
    obtain ⟨a, l, b⟩ := n
    simp only [Order.out] at h
    split_ifs at h <;> cases h <;> dsimp only
    exacts [by apply draw_fine <;> intros <;> rfl, by apply owned_fine <;> intros <;> rfl]
  | toss =>
    obtain ⟨a, x⟩ := n
    simp only [Order.out] at h
    split_ifs at h
    cases h
    split
    exacts [by dsimp only; apply owned_fine <;> intros <;> rfl, by dsimp only; apply draw_fine <;> intros <;> rfl]
  | bit => simp only [Order.out] at h; split_ifs at h; cases h; exact lin_fine _ _ _ (cells_fine _)
  | ring => simp only [Order.out] at h; split_ifs at h; cases h; exact nonce_fine ..
  | zero => simp only [Order.out] at h; split_ifs at h; cases h; dsimp only; apply draw_fine <;> intros <;> rfl
  | lane => simp only [Order.out] at h; split_ifs at h; cases h; dsimp only; apply draw_fine <;> intros <;> rfl
  | key => simp only [Order.out] at h; split_ifs at h; cases h; dsimp only; apply owned_fine <;> intros <;> rfl

theorem reads : Reads (G := F.setting C C') Near (o.program L) where
  role x := (role_fine o L x).imp_right fun ⟨S, φ, f, r⟩ => ⟨S, φ, ⟨fun t m => ⟨(f.1 t m).1.1, (f.1 t m).2.1⟩, fun w m => (f.2 w m).1⟩, r⟩
  mask x a b r := by rw [r.1]; rfl
  claim _ := rfl
  dealers := rfl
  out s n u h := (out_fine o s n u h).1

theorem unseeded : Unseeded := fun p F C C' o L => by
  refine ⟨fun x S φ r => ?_, fun x => up_zero _, fun s n u h => (out_fine o s n u h).2⟩
  have f : FineForm φ := by
    obtain e | ⟨S', φ', f, e | ⟨_, e⟩⟩ := role_fine o L x <;> obtain r | ⟨_, r⟩ := r <;> cases e.symm.trans r <;> exact f
  exact ⟨fun t m => ⟨(f.1 t m).1.2, (f.1 t m).2.2⟩, fun w m => (f.2 w m).2⟩

variable (𝒰 : Finset (Sets p.Party p.f)) (Φ : Finset (Finset p.Party))
/-- Zeros at the other sets, but for `υ`. -/
def keep (k : (F.setting C C').Table) : (F.setting C C').Table := { Table.on (G := F.setting C C') 𝒰 nought Φ k with
  src := fun n U => if U ∈ 𝒰 then k.src n U else ({ (nought : F.Sources × F.Values).1 with round := (k.src n U).1.round }, 0) }
/-- Zero for `υ` where it scales nothing. -/
def drop (k : (F.setting C C').Table) : (F.setting C C').Table :=
  resource k fun n U => if U ∉ 𝒰 ∧ (k.src n U).1.mask = 0 then ({ (k.src n U).1 with round := 0 }, (k.src n U).2) else k.src n U

theorem drop_keep (k : (F.setting C C').Table) : drop 𝒰 (keep 𝒰 Φ k) = Table.on (G := F.setting C C') 𝒰 nought Φ k := by
  simp only [drop, keep, resource, Table.on]
  congr; funext n U
  by_cases h : U ∈ 𝒰 <;> simp [h, nought]

theorem keep_rounds (k : (F.setting C C').Table) (υ : F.Dg → F.Rounds) : keep 𝒰 Φ { k with src := fun rid => withRounds (k.src rid) (υ rid) } =
    { Table.on (G := F.setting C C') 𝒰 nought Φ k with src := fun rid => withRounds ((Table.on (G := F.setting C C') 𝒰 nought Φ k).src rid) (υ rid) } := by
  simp only [keep, Table.on]
  congr; funext n U
  by_cases h : U ∈ 𝒰 <;> simp [h, nought, withRounds]

theorem near_drop (k : (F.setting C C').Table) (n U) : Near ((drop 𝒰 k).src n U) (k.src n U) := by
  simp only [drop]
  split_ifs with h
  · refine ⟨rfl, fun i => ?_⟩
    have : NeZero prime := ⟨by norm_num⟩
    simp only [scaled, h.2, Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add, Nat.zero_div]
    exact (Nat.div_eq_of_lt (ZMod.val_lt _)).symm
  · exact ⟨rfl, fun _ => rfl⟩

/-- The layer below the game is a layer around the adversary. -/
theorem play_keep (N : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) :
    ((play N (F.mailPorts C C') P).via (relisting (keep 𝒰 Φ))).Same (play N (F.mailPorts C C') (members 𝒰 Φ P)) := by
  letI := exactDraws
  let R := Two (fun _ : Bytes => Out) (Turn.Reply (F := F) (C := C) (C' := C') (p.Party → F.Mac) fun z : F.Mail C C' => Call.Ans _ z.call)
  let g : (c : Bytes ⊕ F.Turn C C' (F.Mail C C')) → F.MailPlayer C C' (R c)
    | .inr (.fix k) => call (R := R) (.inr (.fix (Table.on (G := F.setting C C') 𝒰 nought Φ k)))
    | c => call (R := R) c
  let b (c : (F.setting C C').Call) (s : Unit) := (·, s) <$> relisting (keep 𝒰 Φ) c
  have W : Swap.Bridge b (F.mailPorts C C') (F.mailPorts C C') := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have e := Swap.play_serve N (b := b) (E := F.mailPorts C C') (E' := F.mailPorts C C') () (t := fun c (s : Unit) => (·, s) <$> g c) (fun _ _ => ())
    (fun _ _ _ => True) () (fun _ => ⟨rfl, trivial⟩) (fun key υ c h s _ => ⟨?_, KeyOnly.leaves_true _⟩) fun _ => P
  · simp only [b, serve_still, Functor.map_map, id_map'] at e
    exact ((play_exact N _ P).via _).symm.trans (e ▸ play_exact N _ _)
  rcases c with z | z | ⟨a, r⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z <;>
    simp only [g, serve_map, serve_call, Functor.map_map, Swap.hosting]
  · simp only [Swap.serve_hashed, Functor.map_map]
  · exact Swap.turn_hash N key υ h s z
  · exact Swap.turn_key N key υ h s W a r
  · simp only [turnBy]
    split
    · rfl
    · rw [← keep_rounds]; rfl
  · rfl
  · exact Swap.turn_draw N key υ h s W j
  · simp only [turnBy]
    split
    · cases x <;> rfl
    · rfl
  · exact Swap.turn_collect N key υ h s W j n
  · exact Swap.turn_commit N key υ h s j a
  · rfl
  · exact Swap.turn_late N key υ h s x
  · cases z <;> rfl

theorem toAllSets : ToAllSets := fun p F C C' X 𝒰 Φ N P hU hA => by
  constructor
  · have hX (x y) (e : X.profile.parse x = some y) : Reads (G := F.setting C C') Near y.prog := by
      rcases x with o | _
      · simp only [Rules.profile] at e
        split at e <;> cases e
        exact reads _ _
      · cases e
    have a := same_reads hX (fun _ => ⟨rfl, fun _ => rfl⟩) (drop 𝒰) (fun k => ⟨_, rfl, near_drop 𝒰 k⟩)
      ((play N (F.mailPorts C C') P).via (relisting (keep 𝒰 Φ)))
    rw [via_via, show (fun c => (relisting (keep 𝒰 Φ) c).via (relisting (drop 𝒰))) = onMembers (G := F.setting C C') 𝒰 nought Φ from
      funext fun c => by cases c <;> first | rfl | (simp only [relisting, via_call, onMembers]; congr; funext P; exact drop_keep ..)] at a
    rw [onFamily, onMessages, ← pr_same _ (play_keep 𝒰 Φ N P), Env.Pr, Env.Pr, same hU hA, a]
  · intro h h' h'' m b c
    have one {o : Bytes ⊕ F.Turn C C' (F.Mail C C') → Bool} (ho : ∀ k k', o (.inr (.fix k)) = o (.inr (.fix k'))) {n} (hP : P.Calls o n) :
        (members 𝒰 Φ P).Calls o n := by
      rw [← one_mul n]
      exact Prog.Calls.via (o' := o) (k := 1) (fun c => by
        rw [one_mul]
        rcases c with _ | c
        · exact .call _
        · cases c with
          | fix k => exact ho _ k ▸ Prog.Calls.call (o := o) _
          | _ => exact .call _) hP
    exact ⟨one (fun _ _ => rfl) c.1, one (fun _ _ => rfl) c.2.1, one (fun _ _ => rfl) c.2.2.1, one (fun _ _ => rfl) c.2.2.2.1, one (fun _ _ => rfl) c.2.2.2.2⟩

theorem unforgeableOnFamily (e : UnforgeableOnEngine) : UnforgeableOnFamily := fun p F C C' X 𝒰 Φ N P k h h' h'' m b ε a J hU hA cap c => by
  obtain ⟨s, t⟩ := toAllSets p F C C' X 𝒰 Φ N P hU hA
  rw [s]
  exact e p F C C' X N _ k h h' h'' m b ε a J cap (t _ _ _ _ _ c)

end MoulinTables.Run.Family
