import Cost.Proof.Recipe.Record
import ShortLived.Proof.Kept
/-! # The ledger and the values drawn ahead, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
variable {E : Library} {O : Oracles} {v : Val} {c c' : Code} {m m' cap B : ℕ}

/-- The number of sessions is a constant of at most 2^13. -/
class Few (cap : ℕ) : Prop where out : cap ≤ 8192
theorem Few.size [h : Few cap] : cap.size ≤ 14 := Nat.size_le.2 (by have := h.out; omega)
instance (priority := 1200) [h : Few cap] : Up E v cap 8192 (.num cap) 15 :=
  ⟨⟨_, _, rfl, ⟨rfl, h.out⟩, Nat.succ_le_succ Few.size⟩⟩
instance (priority := 1200) [Few cap] : Sized (.num cap) 15 := ⟨Nat.succ_le_succ Few.size⟩
abbrev slotRep (cap : ℕ) : Rep (Fin cap) := sized (wd 8192)
section
variable {α β : Type} {r : Rep α} {r' : Rep β} {x : α} {a b d : Val}
theorem ev_fst (h : r x a) : Ev E (pair a b) x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_ff (h : r x a) : Ev E (pair (pair a b) d) x r (.comp .fst .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_sf (h : r x b) : Ev E (pair (pair a b) d) x r (.comp .snd .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_both {y : β} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem ex_bind {p : Prog O.Q O.R α} {k : α → Prog O.Q O.R β} (h : Ex O.library 0 O.port v p r c m)
    (h' : ∀ z : Held r, Ex O.library 0 O.port (pair v z.w) (k z.a) r' c' m') :
    Ex O.library 0 O.port v (p >>= k) r' (.comp c' (.pair .id c)) (m + m' + 3) := Ex.bind (f := fun _ => r') (h := h) (h' := h')
end

/-! ## Charges -/
def cosines512 (t : Fin 512) : ℤ := cosTab t
theorem cos_size : ∀ t, (code (cosines512 t)).size ≤ 21 := by decide +kernel
theorem cos_made : Made 12000 fun c => ∀ E v, Ev E v cosines512 (table (sized 21)) c 60000 := by
  have s : (code cosines512).size ≤ 11300 := by decide +kernel
  refine ⟨_, fun E v => Ev.le ((⟨_, _, run_quote E v (code cosines512), listed_code' cos_size, s⟩ :
    Ev E v cosines512 (listed (sized 21)) _ 11300).load fun _ => inferInstance) (by decide +kernel), ?_⟩
  have : Sized (quote (code cosines512)) 11300 := ⟨(size_quote _).trans_le s⟩
  exact Sized.out.trans (by decide +kernel)
where listed_code' {f : Fin 512 → ℤ} (h : ∀ t, (code (f t)).size ≤ 21) : listed (sized 21) f (code f) :=
  ⟨_, code_listed f, fun t => ⟨rfl, h t⟩⟩
def turn (x : ℕ) : Fin 512 := ⟨x % 2 ^ 9, Nat.mod_lt _ (by decide)⟩
instance {x b} [h : Ev E v (x % 2 ^ 9) (sized b) c m] : Ev E v (turn x) (sized b) c m := h.fin rfl
def chargeBy (T : Fin 512 → ℤ) (c : Fin 256 → ℤ) (j : Fin 128) : ℕ :=
  ((∑ k : Fin 256, c k * T (turn (k.val * (2 * j.val + 1)))).natAbs + 25) ^ 2 +
    ((∑ k : Fin 256, c k * T (turn (k.val * (2 * j.val + 1) + 384))).natAbs + 25) ^ 2
theorem chargeBy_eq : chargeBy cosines512 = charge := by
  have e (x : ℕ) : cosines512 (turn x) = cosTab x := by simp [cosines512, turn, cosTab]
  funext c j; simp only [chargeBy, e]; rfl
/-- A challenge with its charges, none above the worst. -/
abbrev dues : Rep (Fin 128 → ℕ) := table (upto worst)
theorem charge_made : Made 1000 fun c => ∀ E (k : Fin 256 → ℤ) u w, table (sized 21) cosines512 u → ball k w → (∀ j, charge k j ≤ worst) →
    Ev E (pair u w) (charge k) dues c 110000000 :=
  ⟨_, fun E k u w p p' h => by
    have : Has _ cosines512 u := ⟨p⟩; have : Has _ k w := ⟨p'⟩
    refine Ev.le (Ev.as (e := fun j => chargeBy cosines512 k j) (r := table (sized _)) (by unfold chargeBy; infer_instance)
      fun _ q j => ⟨by rw [(q j).1, chargeBy_eq]; rfl, h j⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
abbrev fair : Rep (Fin 256 → ℤ) := fun k w => ball k w ∧ ∀ j, charge k j ≤ worst
theorem ev_at {α β : Type} [Data α] {r : Rep β} {f : α → β} {x : α} {b : ℕ} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ a b => ⟨b.1 ▸ a _, Nat.mul_le_mul_left 2 b.2⟩
theorem charges_made (cap : ℕ) [Few cap] : Made 13200 fun c => ∀ E (cs : Fin cap → Fin 256 → ℤ) w, table fair cs w →
    Ev E w (fun k => charge (cs k)) (table dues) c 902000000000 :=
  ⟨_, fun E cs w p => Ev.le ((cos_made.spec E w).keep fun u q => evTable (N := 8192) (s := fun _ => dues) (f := fun k => charge (cs k))
    (h := fun i => (ev_sf q).via (ev_at (ev_ff p) (ev_snd i.ok))
      fun _ _ a b => charge_made.spec E _ _ _ a b.1 b.2)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## Kept challenges -/
/-- The sums of the kept charges before slot i. -/
def paid (B : ℕ) (cs : ℕ → Fin 256 → ℤ) (i : ℕ) (j : Fin 128) : ℕ := ∑ k ∈ range i, charge (keptAt B cs k) j
def nextSums (B : ℕ) (s d : Fin 128 → ℕ) : Prop × (Fin 128 → ℕ) :=
  if ∀ j, s j + d j ≤ B * 2 ^ 32 then (True, fun j => s j + d j) else (False, fun j => s j + 1250)
theorem next_made (B : ℕ) (hB : B ≤ 2 ^ 20) : Made 300 fun c => ∀ E s d u w, table (sized 60) s u → dues d w →
    Ev E (pair u w) (nextSums B s d) (both (sized 2) (table (sized 61))) c 200000 := by
  have s : B.size ≤ 21 := Nat.size_le.2 (by omega)
  have s' : wd B ≤ 22 := wd_eq B ▸ Nat.succ_le_succ s
  have : Fixed B := ⟨⟩
  have ww : wd worst = 45 := by decide +kernel
  apply Exists.intro
  refine ⟨fun E s d u w p p' => ?_, ?_⟩
  · have : Has _ s u := ⟨p⟩; have : Has (table (sized 45)) d w := ⟨fun j => ww ▸ Sub.out _ _ (p' j)⟩
    exact Ev.mono (r := both (sized _) (table (sized _))) (by unfold nextSums; infer_instance)
      (fun _ q => ⟨sized_le (by decide +kernel) q.1, fun j => sized_le (by decide +kernel) (q.2 j)⟩)
      (by generalize wd B = j at s' ⊢; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by generalize B.size = j at s ⊢; norm_num [wd_eq, size_log]; omega)
theorem charge_zero (j) : charge 0 j = 1250 := by simp [charge, re, im]
theorem next_paid (cs : ℕ → Fin 256 → ℤ) (i : ℕ) : nextSums B (paid B cs i) (charge (cs i)) =
    (Fits B (keptUpTo B cs i ++ [cs i]), paid B cs (i + 1)) := by
  unfold nextSums paid
  simp only [sum_range_succ]
  split_ifs with h
  · have h := (fits_iff i).2 h
    rw [keptAt, if_pos h, eq_true h]
  · have h := mt (fits_iff i).1 h
    rw [keptAt, if_neg h, eq_false h]; simp only [charge_zero]
theorem paid_le {cs : ℕ → Fin 256 → ℤ} {n : ℕ} (h : ∀ k < n, ∀ j, charge (cs k) j ≤ worst) (j) : paid B cs n j ≤ n * worst :=
  (sum_le_sum fun k hk => (charge_keptAt_le k j).trans (h k (mem_range.1 hk) j)).trans (by simp)
theorem flags_made (cap B : ℕ) [Few cap] (hB : B ≤ 2 ^ 20) : Made 500 fun c => ∀ E (cs : ℕ → Fin 256 → ℤ) w,
    table dues (fun k : Fin cap => charge (cs k)) w →
    Ev E w (fun k : Fin cap => Fits B (keptUpTo B cs k ++ [cs k])) (table (sized 2)) c 1650000000 :=
  ⟨_, fun E cs w p => by
    have few := Few.out (cap := cap)
    have z : Ev E w (fun _ : Fin 128 => (0 : ℕ)) (table (sized 60)) (.num 0) 1 :=
      ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨rfl, by decide⟩, le_rfl⟩
    refine Ev.le (Ev.comp (e := ()) (r := fun _ t => table (sized 2) (fun k : Fin cap => Fits B (keptUpTo B cs k ++ [cs k])) t.snd) (m' := 1) (c' := .snd)
      (Ev.upToBy (N := 8192) (x := ()) (r := fun _ t => t = pair (num 0) (num 0)) (m := 200200) (c' := .pair (.num 0) (.num 0))
        (c := .comp (.pair (.comp .snd .snd) (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.comp .fst .snd))))
          (.pair .id (.comp (next_made B hB).code (.pair (.comp .fst .snd) (ap .get (.comp .fst .fst) (.comp .snd .fst))))))
        (fun i t => table (sized 60) (paid B cs i) t.fst ∧ ∀ k : Fin cap, k.val < i →
          sized 2 (Fits B (keptUpTo B cs k ++ [cs k])) (t.snd.get (code k).path))
        Up.ev ⟨_, 3, rfl, rfl, le_rfl⟩ ?_ ?_ fun t q k => q.2 k k.isLt) fun t q => ⟨_, _, rfl, q, le_rfl⟩) (by decide +kernel)
    · rintro _ rfl
      exact ⟨fun j => by rw [show (pair (num 0) (num 0)).fst = num 0 from rfl, get_zero]; exact ⟨rfl, by decide⟩, fun _ h => nomatch h⟩
    · intro i hi s ⟨q, q'⟩
      have si : Nat.size i ≤ 14 := (Nat.size_le_size hi.le).trans Few.size
      have h1 : Ev E (pair (pair w (num i)) s) (paid B cs i) _ (.comp .fst .snd) 3 := ⟨_, _, rfl, q, le_rfl⟩
      have h2 : Ev E (pair (pair w (num i)) s) (charge (cs i)) dues (ap .get (.comp .fst .fst) (.comp .snd .fst)) (3 + 3 + 1 + 30 + 1) :=
        (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ t => t = w) (.comp .fst .fst) 3).op .get
          (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ t => t = num i) (.comp .snd .fst) 3) fun _ _ a b => by
            subst a b; exact ⟨p ⟨i, hi⟩, by change 2 * (i.size + 1) ≤ 30; omega⟩
      refine Ev.le ((h1.via h2 ((next_made B hB).spec E _ _)).keep (m' := 60) fun u g => ?_) (by decide)
      rw [next_paid] at g
      refine ⟨pair u.snd (s.snd.put (num i).path u.fst), 3 + (5 + (5 + 3 + 1) + 1 + 2 * (i.size + 1) + 1) + 1, rfl, ⟨fun j => ⟨(g.2 j).1, ?_⟩,
        fun k hk => ?_⟩, by omega⟩
      · change (u.snd.get _).size ≤ 60
        rw [(g.2 j).1]
        have := paid_le (B := B) (cs := cs) (n := i + 1) (fun k hk j => (p ⟨k, by omega⟩ j).2) j
        exact Nat.succ_le_succ (Nat.size_le.2 (this.trans_lt ((Nat.mul_le_mul_right worst (show i + 1 ≤ 8192 by omega)).trans_lt (by decide +kernel))))
      · change sized 2 _ ((s.snd.put (num i).path u.fst).get (num k).path)
        rw [get_put]
        split_ifs with e
        · obtain rfl : k.val = i := Val.num.inj e
          exact g.1
        · exact q' k (by have : k.val ≠ i := fun u => e (congrArg num u); omega),
    Sized.out.trans (by decide +kernel)⟩
def chosen (f : Fin cap → Prop) (cs : Fin cap → Fin 256 → ℤ) (z : Fin 256 → ℤ) (k : Fin cap) : Fin 256 → ℤ := if f k then cs k else z
theorem chosen_made (cap : ℕ) [Few cap] : Made 200 fun c => ∀ E f (cs : Fin cap → Fin 256 → ℤ) u w, table (sized 2) f u → table ball cs w →
    Ev E (pair u w) (chosen f cs 0) (table ball) c 1500000 :=
  ⟨_, fun E f cs u w p p' => Ev.le ((inferInstance : Ev E (pair u w) (fun _ : Fin 256 => (0 : ℤ)) (table (sized 3)) _ _).keep fun t (q : table (sized 3) (fun _ : Fin 256 => (0 : ℤ)) t) =>
    have : Has _ f u := ⟨p⟩; have : Has _ cs w := ⟨p'⟩
    have : Has ball (0 : Fin 256 → ℤ) t := ⟨fun i => sized_le (show 3 ≤ 5 by decide) (q i)⟩
    (inferInstance : Ev E (pair (pair u w) t) (fun k => if f k then cs k else 0) (table ball) _ _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## The values drawn ahead -/
def aheadBy (O : Oracles) (cap : ℕ) : Prog O.Q O.R ((Fin cap → Out) × (Fin cap → Fin 256 → ℤ)) := do
  let outs ← sample (unif (Fin cap → Out))
  (outs, ·) <$> each cap fun k => sampleInBall <$> O.hash (take 48 (outs k))
def spread {α : Type} [Zero α] (f : Fin cap → α) (k : ℕ) : α := if h : k < cap then f ⟨k, h⟩ else 0
theorem spread_fin {α : Type} [Zero α] (f : Fin cap → α) (k : Fin cap) : spread f k = f k := dif_pos k.isLt
theorem ahead_hash (S : Signer) : (ahead S).via O.hash = (fun x => (spread x.1, spread x.2)) <$> aheadBy O S.cap := by
  simp only [ahead, aheadBy, Common.via_bind, Common.via_sample, Common.via_each, Common.via_map, Common.via_call, Common.via_pure]
  rw [_root_.map_bind]
  exact bind_congr fun outs => by rw [Functor.map_map, map_eq_pure_bind]; rfl
theorem ahead_made (cap : ℕ) [Few cap] : Made 2000 fun c => ∀ (O : Oracles) w, Ex O.library 0 O.port w (aheadBy O cap)
    (both (table out256) (table fair)) c (21000000000 + 8192 * O.fix + 8192 * 390 * O.slope) := by
  apply Exists.intro
  refine ⟨fun O w => ?_, ?_⟩
  · refine (ex_bind (inferInstance : Ex O.library 0 O.port w (sample (unif (Fin cap → Out))) (table (sized (8 * 256 + 2))) _ _)
      fun o => Ex.mapBy (r := table fair) (r' := both (table out256) (table fair)) (Ex.each (N := 8192) (s := fun _ => fair) (h := fun i =>
        Ex.mapBy (r' := fair) (inferInstance : Ex O.library 0 O.port (pair (pair w o.w) i.w) (O.hash (take 48 (o.a i.a))) out256 _ _) fun y =>
          (inferInstance : Ev O.library (pair _ y.w) (sampleInBall y.a) (table (sized 5)) _ _).as fun _ q =>
            (⟨q, fun j => (chargeBounds y.a j).2⟩ : fair _ _))) fun z => ev_both (ev_sf o.ok) (ev_snd z.ok)).mono (fun _ _ => id) ?_
    norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul]; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short
