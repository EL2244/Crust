import MoulinHelped.Proof.LinkHpairBox
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHpairWalk
/-! # The program over the box of hidden names -/
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hpair
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open MoulinMajority.Linking.Hide (Coup)
open MoulinHelped.Linking.Hpair (toDig toDig_ofFn ofFn_toDig)
variable {G : Setup} {β σ τ : Type}

abbrev Rest := Bytes × Bytes
abbrev may (M : ℕ) : Fin M → Rest → Prop := fun _ x => x.1 ≠ label "pair"
abbrev KReply (M : ℕ) : Keyed.Call Common.Dig (may M) → Type := Keyed.Call.Reply (N := Common.Dig) (fun _ : Rest => Stream) (may M)
abbrev Kp (M : ℕ) := Prog (Keyed.Call Common.Dig (may M) ⊕ (Cell ⊕ Names)) (Two (KReply M) LA)
abbrev Bc (M : ℕ) := Keyed.Cell Common.Dig (Fin M) Rest
abbrev BA (M : ℕ) := Two LA (Keyed.Cell.Ans (N := Common.Dig) (H := Fin M) fun _ : Rest => Stream)
abbrev Bp (M : ℕ) := Prog ((Cell ⊕ Names) ⊕ Bc M) (BA M)
abbrev νL := laws Cell.law Names.law
abbrev νB (M : ℕ) := laws νL (Keyed.Cell.law (N := Common.Dig) (H := Fin M) fun _ : Rest => unif Stream)
scoped instance {M : ℕ} : DecidableEq ((Cell ⊕ Names) ⊕ Bc M) := fun a b => propDecidable (a = b)
variable (M : ℕ)
def boxed : (x : Svc G ⊕ (Cell ⊕ Names)) → Kp M (SA G x)
  | .inl (.ask _ key w y _) => if key.length = 64 then .ask (.inl (.ask (toDig key) (w, y))) .ret else .ask (.inr (.inl (.pub (.prf key w y)))) .ret
  | .inl (.eval _ c w y ok) => if h : c < M then .ask (.inl (.eval ⟨c, h⟩ (w, y) ok)) .ret else pure (0 : Stream)
  | .inl (.show _ c) => if h : c < M then .ask (.inl (.show ⟨c, h⟩)) fun v => .ret (List.ofFn v) else pure ([] : Bytes)
  | .inr z => .ask (.inr z) .ret
def spot (late : Bool) : Cell ⊕ Names → (Cell ⊕ Names) ⊕ Bc M
  | z@(.inl (.own (κ, c, w, y))) => if h : late ∧ κ = 1 ∧ c < M then .inr (.own ⟨c, h.2.2⟩ (w, y)) else .inl z
  | z@(.inl (.pub (.prf key w y))) => if key.length = 64 ∧ w ≠ label "pair" then .inr (.base (toDig key) (w, y)) else .inl z
  | z@(.inr (.pair c)) => if h : ¬ late ∧ c < M then .inr (.name ⟨c, h.2⟩) else .inl z
  | z => .inl z
def read (late : Bool) : (z : Cell ⊕ Names) → Bp M (LA z)
  | .inl (.own (κ, c, w, y)) => if h : late ∧ κ = 1 ∧ c < M then .ask (.inr (.own ⟨c, h.2.2⟩ (w, y))) .ret
      else .ask (.inl (.inl (.own (κ, c, w, y)))) .ret
  | .inl (.pub (.prf key w y)) => if key.length = 64 ∧ w ≠ label "pair" then .ask (.inr (.base (toDig key) (w, y))) .ret
      else .ask (.inl (.inl (.pub (.prf key w y)))) .ret
  | .inr (.pair c) => if h : ¬ late ∧ c < M then .ask (.inr (.name ⟨c, h.2⟩)) .ret else .ask (.inl (.inr (.pair c))) .ret
  | z => .ask (.inl z) .ret
def back : (Cell ⊕ Names) ⊕ Bc M → Cell ⊕ Names
  | .inl z => z | .inr (.own h x) => .inl (.own (1, h, x.1, x.2)) | .inr (.base n x) => .inl (.pub (.prf (List.ofFn n) x.1 x.2))
  | .inr (.name h) => .inr (.pair h)
theorem back_spot (late : Bool) : LeftInverse (back M) (spot M late) := by
  rintro (((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | c | _) <;> try rfl
  · rw [spot]; split_ifs with h
    exacts [by rw [back, ofFn_toDig h.1], rfl]
  · rw [spot]; split_ifs with h
    exacts [by obtain ⟨-, rfl, -⟩ := h; rfl, rfl]
  · rw [spot]; split_ifs <;> rfl
theorem read_spot (late : Bool) (z : Cell ⊕ Names) : ∃ (z' : (Cell ⊕ Names) ⊕ Bc M) (m : _ → LA z), spot M late z = z' ∧
    (νB M z').map m = νL z ∧ read M late z = m <$> call z' := by
  have side (z) (a : spot M late z = .inl z) (b : read M late z = .ask (.inl z) .ret) : ∃ (z' : (Cell ⊕ Names) ⊕ Bc M) (m : _ → LA z),
      spot M late z = z' ∧ (νB M z').map m = νL z ∧ read M late z = m <$> call z' := ⟨.inl z, id, a, PMF.map_id _, b⟩
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | c | _ <;> try exact side _ rfl rfl
  · by_cases h : key.length = 64 ∧ w ≠ label "pair"
    exacts [⟨.inr (.base (toDig key) (w, y)), id, if_pos h, PMF.map_id _, if_pos h⟩, side _ (if_neg h) (if_neg h)]
  · by_cases h : late ∧ κ = 1 ∧ c < M
    exacts [⟨.inr (.own ⟨c, h.2.2⟩ (w, y)), id, dif_pos h, PMF.map_id _, dif_pos h⟩, side _ (dif_neg h) (dif_neg h)]
  · by_cases h : ¬ late ∧ c < M
    exacts [⟨.inr (.name ⟨c, h.2⟩), id, dif_pos h, PMF.map_id _, dif_pos h⟩, side _ (dif_neg h) (dif_neg h)]
variable {M}
theorem read_prf (late : Bool) (v : Common.Dig) {w} (ok : w ≠ label "pair") (y) :
    read M late (.inl (.pub (.prf (List.ofFn v) w y))) = .ask (.inr (.base v (w, y))) .ret := by
  rw [read, if_pos ⟨List.length_ofFn .., ok⟩, toDig_ofFn]
theorem read_free (late : Bool) {z} (h : Free z) : read M late z = .ask (.inl z) .ret := by
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | c | _ <;> try rfl
  · rw [read, if_neg fun u => u.2 h]
  · rw [read, dif_neg fun u => h u.2.1]
  · exact h.elim
/-- One call of a cell on both sides, under a property that each new value keeps. -/
theorem coup_one {α α' : Type} (z : (Cell ⊕ Names) ⊕ Bc M) {f : BA M z → α} {f' : BA M z → α'} {U} {P : α → Tab (BA M) → α' → Tab (BA M) → Prop}
    (old : ∀ v, U z = some v → P (f v) U (f' v) U) (new : U z = none → ∀ v, P (f v) (update U z (some v)) (f' v) (update U z (some v))) :
    Coup (νB M) (νB M) (.ask z fun v => .ret (f v)) U (.ask z fun v => .ret (f' v)) U P :=
  .cell id (PMF.map_id _) (Option.map_id_apply ..).symm (fun v h => .ret (old v h)) fun h v => .ret (new h v)
/-- Two ways to serve the calls of a walk, related on equal tables. -/
theorem walk_coup {a : (x : Svc G ⊕ (Cell ⊕ Names)) → σ → Bp M (SA G x × σ)} {b : (x : Svc G ⊕ (Cell ⊕ Names)) → τ → Bp M (SA G x × τ)}
    (J : List (ℕ × Bytes) → σ → τ → Tab (BA M) → Prop)
    (one : ∀ x L s t U, Fits M L x → J L s t U → Coup (νB M) (νB M) (a x s) U (b x t) U fun y U y' U' =>
      y.1 = y'.1 ∧ U = U' ∧ J (nxt L x y.1) y.2 y'.2 U) {p : Sv G β} {P} : ∀ {L s t U}, Walk M L p P → J L s t U →
      Coup (νB M) (νB M) (p.serve a s) U (p.serve b t) U fun y U y' U' => y.1 = y'.1 ∧ U = U' ∧ ∃ L', P y.1 L' ∧ J L' y.2 y'.2 U := by
  induction p with
  | ret r => exact fun h j => .ret ⟨rfl, rfl, _, h, j⟩
  | draw q k ih => exact fun h j => .draw fun c => ih c (h c) j
  | ask x k ih =>
    refine fun h j => (one x _ _ _ _ h.1 j).bind ?_
    rintro ⟨y, s₁⟩ U₁ ⟨y', t₁⟩ _ ⟨rfl, rfl, j₁⟩
    exact ih y (h.2 y) j₁

/-! ## Names from the start -/
abbrev early (M : ℕ) := Hop.under (V := Keyed.Cell.Ans fun _ : Rest => Stream) LA (Key.earlyCall (N := Common.Dig) (Y := fun _ : Rest => Stream) (may M))
abbrev late (M : ℕ) := Hop.under (V := Keyed.Cell.Ans fun _ : Rest => Stream) LA (Key.lateCall (N := Common.Dig) (Y := fun _ : Rest => Stream) (may M))
def plainly (M : ℕ) (b : Bool) (L : ℕ) (x : Svc G ⊕ (Cell ⊕ Names)) (u : Unit) : Bp M (SA G x × Unit) := (·, u) <$> (impl L x).via (read M b)
/-- Each shown key is the name of its handle. -/
def Held (L : List (ℕ × Bytes)) (U : Tab (BA M)) : Prop := ∀ x ∈ L, ∃ (h : x.1 < M) (n : Common.Dig), x.2 = List.ofFn n ∧ U (.inr (.name ⟨x.1, h⟩)) = some n
theorem Held.put {L U} (j : Held (M := M) L U) {z} (h : U z = none) (v) : Held L (update U z (some v)) := fun x m => by
  obtain ⟨l, n, e, u⟩ := j x m
  refine ⟨l, n, e, (update_of_ne ?_ ..).trans u⟩
  rintro rfl; rw [u] at h; cases h
theorem held_one {α α' : Type} {L U} (j : Held (M := M) L U) (z) {f : BA M z → α} {f' : BA M z → α'} {P : α → α' → Prop} (h : ∀ v, P (f v) (f' v)) :
    Coup (νB M) (νB M) (.ask z fun v => .ret (f v)) U (.ask z fun v => .ret (f' v)) U fun y U y' U' => P y y' ∧ U = U' ∧ Held L U :=
  coup_one z (fun v _ => ⟨h v, rfl, j⟩) fun u v => ⟨h v, rfl, j.put u v⟩
theorem early_one (x : Svc G ⊕ (Cell ⊕ Names)) (L) (U) (ok : Fits M L x) (j : Held L U) :
    Coup (νB M) (νB M) (plainly M false 3 x ()) U ((boxed M x).serve (early M) ()) U fun y U y' U' =>
      y.1 = y'.1 ∧ U = U' ∧ Held (nxt L x y.1) U := by
  have name (c) (l : c < M) : read M false (.inr (.pair c)) = .ask (.inr (.name ⟨c, l⟩)) .ret := by rw [read, dif_pos ⟨by simp, l⟩]
  rcases x with (⟨s, key, w, y, o⟩ | ⟨s, c, w, y, o⟩ | ⟨s, c⟩) | z
  · have e : impl (G := G) 3 (.inl (.ask s key w y o)) = call (Sum.inl (Cell.pub (.prf key w y))) := if_pos ⟨by decide, o⟩
    rw [plainly, e, via_call, read, boxed]
    by_cases u : key.length = 64
    · rw [if_pos ⟨u, o⟩, if_pos u]; exact held_one j _ (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
    · rw [if_neg fun v => u v.1, if_neg u]; exact held_one j _ (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
  · obtain ⟨rfl, -, l⟩ := ok
    have base (n : Common.Dig) {U} (j : Held s.shownPairs U) : Coup (νB M) (νB M) ((·, ()) <$> (pub (.prf (List.ofFn n) w y)).via (read M false)) U
        (.ask (.inr (.base n (w, y))) fun v => .ret (v, ())) U fun y U y' U' => y.1 = y'.1 ∧ U = U' ∧ Held s.shownPairs U := by
      rw [show pub (.prf (List.ofFn n) w y) = call (Sum.inl (Cell.pub (.prf (List.ofFn n) w y))) from rfl, via_call, read_prf _ _ o]
      exact held_one j _ (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
    rw [plainly, impl, if_pos (by decide), boxed, dif_pos l, pairKey]
    cases e : s.shownPairs.lookup c with
    | some b =>
      obtain ⟨_, n, rfl, u⟩ := j _ (MoulinHelped.Linking.Hide.lookup_mem e)
      exact .heldRight (z' := Sum.inr (Keyed.Cell.name (⟨c, l⟩ : Fin M))) u (base n j)
    | none =>
      rw [Option.elim_none, if_neg (by decide)]
      show Coup _ _ ((·, ()) <$> (read M false (.inr (.pair c)) >>= fun v => (pub (.prf (List.ofFn v) w y)).via (read M false))) _ _ _ _
      rw [name c l]
      exact .cell (z := Sum.inr (Keyed.Cell.name (⟨c, l⟩ : Fin M))) (z' := Sum.inr (Keyed.Cell.name (⟨c, l⟩ : Fin M))) id (PMF.map_id _) (Option.map_id_apply ..).symm
        (fun v _ => base v j) fun u v => base v (j.put u v)
  · obtain ⟨rfl, l, u⟩ := ok
    have e : s.shownPairs.lookup c = none := List.lookup_eq_none_iff.2 fun x m => by
      simp only [bne_iff_ne]; rintro rfl; exact u (List.mem_map_of_mem m)
    rw [plainly, impl, if_pos (by decide), boxed, dif_pos l, pairKey, e, Option.elim_none, if_neg (by decide)]
    show Coup _ _ ((·, ()) <$> (read M false (.inr (.pair c)) >>= fun v => pure (List.ofFn v))) _ _ _ _
    rw [name c l]
    have more {U} (j : Held s.shownPairs U) (v : Common.Dig) (h : U (.inr (.name ⟨c, l⟩)) = some v) : Held (s.shownPairs ++ [(c, List.ofFn v)]) U :=
      fun x m => (List.mem_append.1 m).elim (j x) fun m => List.mem_singleton.1 m ▸ ⟨l, v, rfl, h⟩
    exact coup_one (.inr (.name ⟨c, l⟩)) (fun v h => ⟨rfl, rfl, more j v h⟩) fun h v => ⟨rfl, rfl, more (j.put h v) v (update_self ..)⟩
  · rw [plainly, impl, via_call, read_free _ ok]
    exact held_one j (.inl z) (P := fun y y' : LA z × Unit => y.1 = y'.1) fun _ => rfl

/-! ## Names at the fall -/
def listed (l : List (Fin M × Common.Dig)) : List (ℕ × Bytes) := l.map fun p => (p.1.val, List.ofFn p.2)
theorem same_one {U} (z) (l : List (Fin M × Common.Dig)) : Coup (νB M) (νB M) (.ask z fun v => .ret (v, l)) U (.ask z fun v => .ret (v, ())) U
    fun y U y' U' => y.1 = y'.1 ∧ U = U' ∧ listed l = listed y.2 := coup_one z (fun _ _ => ⟨rfl, rfl, rfl⟩) fun _ _ => ⟨rfl, rfl, rfl⟩
theorem shown_eq (l : List (Fin M × Common.Dig)) {key w : Bytes} (u : key.length = 64) (o : w ≠ label "pair") (y) :
    ((listed l).find? (·.2 = key)).map (·.1) = (Key.shownAt (may M) l (toDig key) (w, y)).map (·.val) := by
  unfold Key.shownAt listed
  rw [List.find?_map, Option.map_map, Option.map_map]
  refine congrArg₂ _ rfl (congrArg (l.find? ·) (funext fun p => ?_))
  simp only [comp, decide_eq_decide]
  exact ⟨fun v => ⟨by rw [← v, toDig_ofFn], o⟩, fun v => by rw [v.1, ofFn_toDig u]⟩
theorem own_one {s : HiddenStore G} (h : NoOne s) (c w y) : s.own (1, c, w, y) = call (Cell.own (1, c, w, y)) := by
  have : s.fixed.lookup (1, c, w, y) = none := List.lookup_eq_none_iff.2 fun x m => by
    simp only [bne_iff_ne]; rintro e; exact h x m (e ▸ rfl)
  rw [HiddenStore.own, this]
theorem read_own (h : Fin M) (w y) : (cells (call (Cell.own (1, h.val, w, y)))).via (read M true) = .ask (.inr (.own h (w, y))) .ret := by
  show read M true (.inl (.own (1, h.val, w, y))) >>= pure = _
  rw [read, dif_pos ⟨rfl, rfl, h.2⟩]; rfl
theorem late_one (x : Svc G ⊕ (Cell ⊕ Names)) (l) (U) (ok : Fits M (listed l) x) :
    Coup (νB M) (νB M) ((boxed M x).serve (late M) l) U (plainly M true 4 x ()) U fun y U y' U' =>
      y.1 = y'.1 ∧ U = U' ∧ nxt (listed l) x y.1 = listed y.2 := by
  rcases x with (⟨s, key, w, y, o⟩ | ⟨s, c, w, y, o⟩ | ⟨s, c⟩) | z
  · obtain ⟨e, no⟩ := ok
    have a : impl (G := G) 4 (.inl (.ask s key w y o)) = cells (s.ask (.prf key w y)) := by
      rw [impl, askAt, if_neg fun u => absurd u.1 (by decide)]
    have b : s.ask (.prf key w y) = (((listed l).find? (·.2 = key)).map (·.1)).elim (call (Cell.pub (.prf key w y)))
        fun c => call (Cell.own (1, c, w, y)) := by
      simp only [HiddenStore.ask, if_neg o, e]
      cases (listed l).find? (·.2 = key)
      exacts [rfl, own_one no ..]
    rw [plainly, a, boxed, b]
    by_cases u : key.length = 64
    · rw [if_pos u, shown_eq l u o y]
      show Coup _ _ (second (Key.rd (toDig key) (w, y) l (Key.shownAt (may M) l (toDig key) (w, y))) >>= _) _ _ _ _
      cases Key.shownAt (may M) l (toDig key) (w, y) with
      | none =>
        show Coup _ _ _ _ ((·, ()) <$> (read M true (.inl (.pub (.prf key w y))) >>= pure)) _ _
        rw [read, if_pos ⟨u, o⟩]
        exact same_one (.inr (.base (toDig key) (w, y))) l
      | some p =>
        rw [Option.map_some, Option.elim_some, read_own]
        exact same_one (.inr (.own p (w, y))) l
    · have f : (listed l).find? (·.2 = key) = none := List.find?_eq_none.2 fun p m v => u (by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 m
        rw [← of_decide_eq_true v, List.length_ofFn])
      rw [if_neg u, f]
      show Coup _ _ _ _ ((·, ()) <$> (read M true (.inl (.pub (.prf key w y))) >>= pure)) _ _
      rw [read, if_neg fun v => u v.1]
      exact same_one (.inl (.inl (.pub (.prf key w y)))) l
  · obtain ⟨-, no, u⟩ := ok
    rw [plainly, impl, if_neg (by decide), boxed, dif_pos u, own_one no, read_own ⟨c, u⟩]
    exact same_one (.inr (.own ⟨c, u⟩ (w, y))) l
  · obtain ⟨-, u, v⟩ := ok
    rw [plainly, impl, if_neg (by decide), boxed, dif_pos u]
    show Coup _ _ (second (Key.lateCall (may M) (.show ⟨c, u⟩) l) >>= _) _ _ _ _
    rw [Key.lateCall]; split
    · next p e =>
      exact (v (List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_of_find?_eq_some e),
        congrArg Fin.val (by simpa using List.find?_some e : p.1 = ⟨c, u⟩)⟩)).elim
    · exact .draw fun n => .ret ⟨rfl, rfl, by simp [nxt, listed]⟩
  · rw [plainly, impl, via_call, read_free _ ok]
    exact same_one (.inl z) l
end MoulinHelped.Adaptive.OnBytes.Linking.Hpair
