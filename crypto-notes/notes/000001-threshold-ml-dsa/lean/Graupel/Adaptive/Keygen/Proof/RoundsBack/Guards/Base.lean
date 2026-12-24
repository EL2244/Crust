import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Plan
/-! # Part (b) on real messages, the points and the commitment of h: tools -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}

/-! ## Tables that gain equal values -/
variable (P) in
/-- The same, where G stays as it is in both games. -/
structure Quiet (A : Secret Λ → Prop) (x x' : Ground Λ U) (z z' : Tables Λ U) : Prop where
  gains : Gains P A x x' z z'
  left : x'.2.1.1 = x.2.1.1
  right : ∀ c, z'.1 (.inl c) = z.1 (.inl c)
section
variable {A A' : Secret Λ → Prop} {x x' x'' : Ground Λ U} {z z' z'' : Tables Λ U}
theorem Gains.refl (q : z.2 = x.1) : Gains P A x x z z := ⟨⟨q, fun _ _ => id, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, rfl, rfl⟩
theorem Gains.trans (g : Gains P A x x' z z') (g' : Gains P A x' x'' z' z'') : Gains P A x x'' z z'' := by
  refine ⟨⟨g'.below.1, fun c u m => g'.below.2.1 c u (g.below.2.1 c u m), g'.below.2.2.trans g.below.2.2⟩, fun c => ?_,
    g'.used.trans g.used, g'.vowed.trans g.vowed⟩
  rcases g.cells c with ⟨a, b⟩ | ⟨s, a, b, c'⟩ <;> rcases g'.cells c with ⟨a', b'⟩ | ⟨s', a', b', c''⟩
  exacts [.inl ⟨a'.trans a, b'.trans b⟩, .inr ⟨s', a ▸ a', b ▸ b', c''⟩, .inr ⟨s, a, b, b'.trans (c'.trans a'.symm)⟩, .inr ⟨s, a, b, c''⟩]
theorem Gains.mono (g : Gains P A x x' z z') (l : ∀ c, A c → A' c) : Gains P A' x x' z z' :=
  ⟨g.below, fun c => (g.cells c).imp_right fun m => ⟨l c m.1, m.2⟩, g.used, g.vowed⟩
theorem Gains.same (g : Gains P A x x' z z') {c} (q : x.2.2.1 c = z.1 (.inr c)) : x'.2.2.1 c = z'.1 (.inr c) := by
  rcases g.cells c with ⟨a, b⟩ | ⟨-, -, -, m⟩
  exacts [a.trans (q.trans b.symm), m.symm]
theorem Gains.keeps (g : Gains P A x x' z z') {c u} (q : x.2.2.1 c = some u) : x'.2.2.1 c = some u := by
  rcases g.cells c with ⟨a, -⟩ | ⟨-, a, -⟩
  exacts [a.trans q, nomatch q.symm.trans a]
theorem Gains.off (g : Gains P A x x' z z') {c} (n : ¬ A c) : x'.2.2.1 c = x.2.2.1 c ∧ z'.1 (.inr c) = z.1 (.inr c) :=
  (g.cells c).resolve_right fun m => n m.1
theorem Quiet.refl (q : z.2 = x.1) : Quiet P A x x z z := ⟨.refl q, rfl, fun _ => rfl⟩
theorem Quiet.trans (g : Quiet P A x x' z z') (g' : Quiet P A x' x'' z' z'') : Quiet P A x x'' z z'' :=
  ⟨g.gains.trans g'.gains, g'.left.trans g.left, fun c => (g'.right c).trans (g.right c)⟩
theorem Quiet.mono (g : Quiet P A x x' z z') (l : ∀ c, A c → A' c) : Quiet P A' x x' z z' := ⟨g.gains.mono l, g.left, g.right⟩
end

/-! ## Single calls -/
theorem put_self {ι : Type} {β : ι → Type} {_ : DecidableEq ι} (f : ∀ i, β i) (i : ι) (v : β i) : update f i v i = v := update_self ..
theorem put_ne {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {f : ∀ i, β i} {i j : ι} {v : β i} (n : j ≠ i) : update f i v j = f j :=
  update_of_ne n ..
theorem sheets_deep (c) (z : Tables Λ U) : sheets U (.inl c) z = (Back.Gather.low U c z.2).map fun r => (r.1, z.1, r.2) := by
  simp only [sheets, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem sheets_read (c) (z : Tables Λ U) : sheets U (.inr (.read c)) z =
    (ro (fun c => Wire.Cell.law Λ (.inr c)) c z.1).map fun r => (r.1, r.2, z.2) := by
  simp only [sheets, under, noting]
  rcases q : z.1 c with _ | u
  · rw [ro_none _ q, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rw [ro_some _ q, Option.elim_some, lawWith_pure, PMF.pure_map, PMF.pure_map]
theorem sheets_write (c u) (z : Tables Λ U) : sheets U (.inr (.write c u)) z = .pure ((), update z.1 c u, z.2) := by
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map]
theorem sheets_fill (c u) (z : Tables Λ U) : sheets U (.inr (.fill c u)) z =
    .pure ((z.1 (.inr (.inl c))).getD u, update z.1 (.inr (.inl c)) (some ((z.1 (.inr (.inl c))).getD u)), z.2) := by
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map]
theorem pieces_deep (c) (x : Ground Λ U) : pieces h U e S (.inl c) x = (Back.Gather.low U c x.1).map fun r => (r.1, r.2, x.2) := rfl
theorem pieces_read (c : Read Λ) (x : Ground Λ U) : pieces h U e S (.inr (.inr (.read c))) x =
    (Keygen.Links.Plant.planted (values (T := T) (N := N) h e S) c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2) := PMF.map_comp ..
theorem pieces_vow (c) (x : Ground Λ U) : pieces h U e S (.inr (.inl c)) x =
    (Keygen.Links.Vows.host false c x.2.1).map fun r => (r.1, x.1, r.2, x.2.2) := PMF.map_comp ..
theorem pieces_write (c u) (x : Ground Λ U) : pieces h U e S (.inr (.inr (.write c u))) x =
    .pure ((), x.1, x.2.1, update x.2.2.1 c u, x.2.2.2) := (PMF.map_comp ..).trans (PMF.pure_map ..)
theorem pieces_fill (c u) (x : Ground Λ U) : pieces h U e S (.inr (.inr (.fill c u))) x = .pure ((x.2.2.1 (.inl c)).getD u, x.1, x.2.1,
    update x.2.2.1 (.inl c) (some ((x.2.2.1 (.inl c)).getD u)), x.2.2.2) := (PMF.map_comp ..).trans (PMF.pure_map ..)
theorem law_readAt (c : Read Λ) (x : Ground Λ U) : lawWith (pieces h U e S) (readAt c) x = pieces h U e S (.inr (.inr (.read c))) x :=
  lawWith_call ..
theorem part_fixed (l : Low U) : part (fixed P l) = known P l := by funext c; cases c <;> rfl
/-- A call below keeps the answers that are fixed. -/
theorem low_grows (keep : Retains U) (c) (l : Low U) : ∀ r ∈ (Back.Gather.low U c l).support, ∀ z u, fixed P l z = some u → fixed P r.2 z = some u := by
  intro r m
  rcases c with c | c
  · rw [Back.Gather.low_left] at m
    obtain ⟨w, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rintro ((z | z) | (ω | ω | ω)) u q
    exacts [keep _ _ w m' z u q, q, q, q, q]
  · rw [Back.Gather.low_right] at m
    obtain ⟨w, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have g := (Keygen.Whole.Order.ro_keeps Stream.dist m').1
    rintro ((z | z) | (ω | ω | ω)) u q
    · exact q
    · exact q
    all_goals
      simp only [fixed, known] at q ⊢
      split_ifs at q ⊢
      exacts [q, g _ _ q]
/-- The calls below that are no fall. -/
def Mild : Deep T N F → Prop | .inl (.inl (.inl (.corrupt _))) => False | _ => True
theorem low_fallen {c : Deep T N F} (m : Mild c) (l : Low U) : ∀ r ∈ (Back.Gather.low U c l).support, U.fallen r.2.2 = U.fallen l.2 := by
  intro r q
  rcases c with c | c
  · rw [Back.Gather.low_left] at q
    obtain ⟨w, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    exact U.keeps _ _ (by rintro i rfl; exact m) w q'
  · rw [Back.Gather.low_right] at q
    obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    rfl
theorem deep_same (keep : Retains U) {c : Deep T N F} (m : Mild c) {A} {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1) :
    Exact (fun r r' => r.1 = r'.1 ∧ Quiet P A x r.2 z r'.2) (pieces h U e S (.inl c) x) (sheets U (.inl c) z) := by
  rw [pieces_deep, sheets_deep, q]
  exact .same_map fun r l => ⟨rfl, ⟨⟨rfl, low_grows keep c _ r l, low_fallen m _ r l⟩, fun _ => .inl ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, fun _ => rfl⟩
theorem quiet_put {c : Secret Λ} {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1) (m : x.2.2.1 c = none) (m' : z.1 (.inr c) = none) (u) {a a'} :
    Quiet P (· = c) x (x.1, x.2.1, @update _ _ a x.2.2.1 c (some u), x.2.2.2) z (@update _ _ a' z.1 (.inr c) (some u), z.2) := by
  refine ⟨⟨⟨q, fun _ _ => id, rfl⟩, fun c' => ?_, rfl, rfl⟩, rfl, fun _ => put_ne (f := z.1) Sum.inl_ne_inr⟩
  by_cases n : c' = c
  · subst n; exact .inr ⟨rfl, m, m', (put_self z.1 ..).trans (put_self x.2.2.1 ..).symm⟩
  · exact .inl ⟨put_ne (f := x.2.2.1) n, put_ne (f := z.1) fun l => n (Sum.inr.inj l)⟩
/-- A read that names no party, at a cell on which the tables agree. -/
theorem read_same (c : Secret Λ) {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1) (s : x.2.2.1 c = z.1 (.inr c)) :
    Exact (fun r r' => r.1 = r'.1 ∧ Quiet P (· = c) x r.2 z r'.2 ∧ r.2.2.2.1 c = some r.1)
      (pieces h U e S (.inr (.inr (.read ⟨c, none⟩))) x) (sheets U (.inr (.read (.inr c))) z) := by
  rw [pieces_read, sheets_read]
  unfold Keygen.Links.Plant.planted
  rcases m : x.2.2.1 c with _ | u
  · rw [ro_none _ (s.symm.trans m), Wire.Guard.law_secret, PMF.map_comp, PMF.map_comp]
    exact .same_map fun u _ => ⟨rfl, quiet_put q m (s.symm.trans m) u, by dsimp only [Function.comp]; exact put_self ..⟩
  · rw [ro_some _ (s.symm.trans m), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, .refl q, m⟩
theorem fill_same (c) (u : Lines) {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1) (s : x.2.2.1 (.inl c) = z.1 (.inr (.inl c))) :
    Exact (fun r r' => r.1 = r'.1 ∧ Quiet P (· = .inl c) x r.2 z r'.2)
      (pieces h U e S (.inr (.inr (.fill c u))) x) (sheets U (.inr (.fill c u)) z) := by
  rw [pieces_fill, sheets_fill, ← s]
  rcases m : x.2.2.1 (.inl c) with _ | v
  · exact .pure ⟨rfl, quiet_put q m (s.symm.trans m) u⟩
  · refine .pure ⟨rfl, ?_⟩
    have a {i} : @update _ _ i x.2.2.1 (.inl c) (some v) = x.2.2.1 := m ▸ @update_eq_self _ _ i ..
    have a' {i} : @update _ _ i z.1 (.inr (.inl c)) (some v) = z.1 := (s.symm.trans m) ▸ @update_eq_self _ _ i ..
    simp only [Option.getD_some, a, a']
    exact .refl q
/-- A call of G. -/
theorem hash_same (c : Wire.Spot) {A} {k : Wire.Desk Λ} {B} {n : ℕ} {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1)
    (s : ∀ c, z.1 (.inl c) = x.2.1.1 c) (p : Prints N h k B x.2.1.1 x.2.1.2) (size : {c | x.2.1.1 c ≠ none}.encard ≤ n) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Gains P A x r.2 z r'.2 ∧ (∀ c, r'.2.1 (.inl c) = r.2.2.1.1 c) ∧
        (∀ c u, x.2.1.1 c = some u → r.2.2.1.1 c = some u) ∧ r.2.2.1.1 c = some r.1 ∧ {c | r.2.2.1.1 c ≠ none}.encard ≤ (n + 1 : ℕ) ∧
        Prints N h k B r.2.2.1.1 r.2.2.1.2) 1 ((n + 1 : ℕ) / 2 ^ 512)
      (pieces h U e S (.inr (.inl (.G c))) x) (sheets U (.inr (.read (.inl c))) z) := by
  rw [pieces_vow, sheets_read, Keygen.Links.Vows.host, MoulinUnaided.EngineWire.value, PMF.map_comp, PMF.map_comp]
  rcases m : x.2.1.1 c with _ | u
  · rw [ro_none _ ((s c).trans m), PMF.map_comp]
    intro φ φ' one le
    rw [one_mul, mean_map, mean_map]
    refine (mean_le_add_bad _ (B := fun u => ¬ Prints N h k B (@update _ _ (fun _ _ => propDecidable _) x.2.1.1 c (some u)) x.2.1.2) (fun _ => one _)
      fun u _ good => le _ _ ⟨rfl, ⟨⟨q, fun _ _ => id, rfl⟩, fun c' => .inl ⟨rfl, put_ne (f := z.1) Sum.inr_ne_inl⟩, rfl, rfl⟩, fun c' => ?_,
        fun c' u' l => ?_, by dsimp only [Function.comp]; exact put_self .., ?_, not_not.1 good⟩).trans
      (add_le_add_right (p.put size m) _)
    · dsimp only [Function.comp]
      by_cases n : c' = c
      · subst n; rw [put_self, put_self]
      · rw [put_ne n, put_ne fun l => n (Sum.inl.inj l), s]
    · dsimp only [Function.comp]
      exact (put_ne (by rintro rfl; exact nomatch m.symm.trans l)).trans l
    · push_cast; exact (Keygen.Links.Prints.encard_update ..).trans (add_le_add_left size _)
  · rw [ro_some _ ((s c).trans m), PMF.pure_map, Option.elim_some, PMF.pure_map]
    have same {i} : @update _ _ i x.2.1.1 c (some u) = x.2.1.1 := m ▸ @update_eq_self _ _ i ..
    refine (Coupled.pure ?_).mono (fun _ _ => id) le_rfl zero_le
    simp only [Function.comp, same]
    exact ⟨trivial, .refl q, s, fun _ _ => id, m, size.trans (by exact_mod_cast n.le_succ), p⟩

/-! ## One program over both hosts -/
/-- The program asks for no fall, calls no G, writes nothing, and reads or fills cells of A alone. -/
def Within (A : Secret Λ → Prop) {α : Type} : Lower Λ T N F α → Prop
  | .ret _ => True
  | .draw _ k => ∀ u, Within A (k u)
  | .ask (.inl c) k => Mild c ∧ ∀ u, Within A (k u)
  | .ask (.inr (.read (.inr c))) k => A c ∧ ∀ u, Within A (k u)
  | .ask (.inr (.fill c _)) k => A (.inl c) ∧ ∀ u, Within A (k u)
  | .ask (.inr _) _ => False
section
variable {A : Secret Λ → Prop} {α β : Type}
theorem Within.bind {p : Lower Λ T N F α} {f : α → Lower Λ T N F β} (i : Within A p) (i' : ∀ u, Within A (f u)) : Within A (p >>= f) := by
  show Within A (p.bind f)
  induction p with
  | ret u => exact i' u
  | draw l k ih => exact fun u => ih u (i u)
  | ask c k ih =>
    rcases c with c | ((c | c) | _ | _ | _)
    exacts [⟨i.1, fun u => ih u (i.2 u)⟩, i, ⟨i.1, fun u => ih u (i.2 u)⟩, i, ⟨i.1, fun u => ih u (i.2 u)⟩, i]
theorem Within.map {p : Lower Λ T N F α} {f : α → β} (i : Within A p) : Within A (f <$> p) := i.bind fun _ => trivial
theorem Within.each : ∀ {n : ℕ} {f : Fin n → Lower Λ T N F α}, (∀ j, Within A (f j)) → Within A (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, i => (i 0).bind fun _ => (Within.each fun j => i j.succ).bind fun _ => trivial
theorem Within.among [Zero α] {p : Party → Prop} {f : Party → Lower Λ T N F α} (i : ∀ j, p j → Within A (f j)) : Within A (among p f) :=
  .each fun j => by split_ifs with m; exacts [i j m, trivial]
theorem within_relay (c : Ask) : Within A (reading (relay T N F P) (.inl c) : Lower Λ T N F _) := by
  rcases c with c | (ω | ω | ω)
  · exact ⟨trivial, fun _ => trivial⟩
  all_goals simp only [reading, relay]; split_ifs; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem inside_within {O} {p : Keygen.Links.Base Λ α} (i : Wire.Guard.Inside O A p) :
    Within A (p.via (route O (reading (relay T N F P))) : Lower Λ T N F α) := by
  induction p with
  | ret u => trivial
  | draw l k ih => exact fun u => ih u (i u)
  | ask c k ih =>
    rcases c with ((c | c) | c) | c | c
    exacts [(within_relay (P := P) (.inl (.inl c))).bind fun u => ih u (i u), (within_relay (.inr c)).bind fun u => ih u (i u), i.elim,
      ⟨i.1, fun u => ih u (i.2 u)⟩, ⟨i.1, fun u => ih u (i.2 u)⟩]
theorem within_same (keep : Retains U) {p : Lower Λ T N F α} (i : Within A p) {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1)
    (s : ∀ c, A c → x.2.2.1 c = z.1 (.inr c)) : Exact (fun r r' => r.1 = r'.1 ∧ Quiet P A x r.2 z r'.2)
      (lawWith (pieces h U e S) (p.via down) x) (lawWith (sheets U) p z) := by
  induction p generalizing x z with
  | ret u => exact .pure ⟨rfl, .refl q⟩
  | draw l k ih => exact .same fun u _ => ih u (i u) q s
  | ask c k ih =>
    have go {r : _ × Ground Λ U} {r' : _ × Tables Λ U} (a : r.1 = r'.1) (g : Quiet P A x r.2 z r'.2) (i : Within A (k r.1)) :
        Exact (fun r r' => r.1 = r'.1 ∧ Quiet P A x r.2 z r'.2) (lawWith (pieces h U e S) ((k r.1).via down) r.2)
          (lawWith (sheets U) (k r'.1) r'.2) :=
      a ▸ (ih r.1 i g.gains.below.1 fun c m => g.gains.same (s c m)).imp fun _ _ _ _ u => ⟨u.1, g.trans u.2⟩
    rcases c with c | ((c | c) | _ | ⟨c, u⟩ | _)
    · exact (deep_same keep i.1 q).bind fun _ _ _ _ u => go u.1 u.2 (i.2 _)
    · exact i.elim
    · exact (read_same c q (s _ i.1)).bind fun _ _ _ _ u => go u.1 (u.2.1.mono fun _ l => l ▸ i.1) (i.2 _)
    · exact i.elim
    · exact (fill_same c u q (s _ i.1)).bind fun _ _ _ _ u => go u.1 (u.2.mono fun _ l => l ▸ i.1) (i.2 _)
    · exact i.elim
/-- The real store, as the parts reach it. -/
def real (P : Public) (C : Finset Party) (c : Keygen.Links.Prim Λ) (w : Store Λ) : Pieces Λ T N F (c.Ans × Store Λ) :=
  (fun r => (r.1, r.2.store)) <$> (Vault.real N (relay T N F P) C ⟨w, 0, 0, 0⟩ (.inr c)).via down
theorem real_eq (C : Finset Party) (c : Keygen.Links.Prim Λ) (w : Store Λ) : (real P C c w : Pieces Λ T N F _) =
    (fun r => (r.1, r.2, outs C w.2 c)) <$> ((Ring.answer N ∅ c w.1).via (route (w.2 (caller c)) (reading (relay T N F P)))).via down := by
  rw [real, Vault.real, Wire.Guard.running_prim, via_map, via_map, Functor.map_map, Functor.map_map]
/-- A call of the real store in both games. -/
theorem real_same (keep : Retains U) {C : Finset Party} {c : Keygen.Links.Prim Λ} {V : Vault Λ}
    (i : Wire.Guard.Inside (V.store.2 (caller c)) A (Ring.answer N ∅ c V.store.1)) {x : Ground Λ U} {z : Tables Λ U} (q : z.2 = x.1)
    (s : ∀ c, A c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = { V with store := r.1.2 } ∧ Quiet P A x r.2 z r'.2 ∧
        ∀ p, Leaves p (Ring.answer N ∅ c V.store.1) → p (r.1.1, r.1.2.1) ∧ r.1.2.2 = outs C V.store.2 c)
      (lawWith (pieces h U e S) (real P C c V.store) x) (lawWith (sheets U) (V.real N (relay T N F P) C (.inr c)) z) := by
  rw [real_eq, Vault.real, Wire.Guard.running_prim, Functor.map_map]
  refine map_on ((within_same keep (inside_within i) q s).imp fun r m r' _ u => ⟨congrArg Prod.fst u.1, by rw [u.1], u.2, fun p l => ⟨?_, rfl⟩⟩)
  exact lawWith_leaves (Plays.leaves_via _ (Plays.leaves_via _ l)) _ r m
end
end Graupel.Adaptive.Keygen.RoundsBack.Guard
