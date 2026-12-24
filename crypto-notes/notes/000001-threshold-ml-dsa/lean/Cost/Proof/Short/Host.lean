import Cost.Proof.Short.Ledger
import Cost.Proof.Short.SamplerPlan
import Cost.Statement.ShortKeys
import Cost.Proof.Recipe.Runs
/-! # The simulated signer, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder (Written)
variable {E : Library} {O : Oracles} {v : Val} {c c' : Code} {m m' cap B : ℕ}

/-- What is fixed ahead: seed and matrix, the image part, the values to set, the kept challenges, the hints and the charges. -/
abbrev Pre (cap : ℕ) := (Rho × Mat) × Vec 6 Fq × (Fin cap → Out) × (Fin cap → Fin 256 → ℤ) × (Fin cap → Pair) × (Fin cap → Fin 128 → ℕ)
abbrev pre : Rep (Pre cap) :=
  both (both bytes32 mat) (both (vec 6) (both (table out256) (both (table ball) (both (table (pairOf 60)) (table dues)))))
/-- The key with its image part, and the digest and rotation of each open session. -/
abbrev Dyn (cap : ℕ) := Option (Vec 6 Fq × Vec 6 Fq) × (Fin cap → Option (Bytes × ZMod 512))
abbrev dyn : Rep (Dyn cap) := both (maybe (both (vec 6) (vec 6))) (table (maybe (both (sized 514) (sized 11))))
abbrev Mem (cap : ℕ) := Pre cap × Written × Dyn cap
def memory : Rep (Mem cap) := fun s w => ∃ tbl pw dw, w = pair tbl (pair pw dw) ∧ Tbl s.2.1.length s.2.1 tbl ∧ pre s.1 pw ∧
  dyn s.2.2 dw ∧ s.2.1.length ≤ #{i | (s.2.2.2 i).isSome}
/-- What a move leaves: the reply, the state, and at most one write to the table. -/
def after {β : Type} [Data β] (tbl : Val) : Rep (β × Mem cap) := fun y w => sized (2 ^ 17) y.1 w.fst ∧ memory y.2 w.snd ∧
  (w.snd.fst = tbl ∨ ∃ (x : Bytes) (o : Out), x.length = 832 ∧ w.snd.fst = written tbl x o)
theorem ev_up {α : Type} {r : Rep α} {x : α} {u : Val} (h : Ev E v x r c m) : Ev E (pair v u) x r (.comp c .fst) (m + 2) :=
  (evAfter (c' := .fst) (k := 1) h rfl).le (by omega)

/-! ## The key -/
def keyOf (sis : Bool) (t o : Vec 6 Fq) : Vec 6 Fq × Vec 6 Fq := if sis then (t, t - o) else (t + o, t)
def keyed (sis : Bool) (t o : Vec 6 Fq) (d : Dyn cap) : Option (Vec 6 Fq) × Dyn cap :=
  d.1.elim (some (keyOf sis t o).1, some (keyOf sis t o), d.2) fun _ => (none, d)
theorem keyOf_made (sis : Bool) : Made 300 fun c => ∀ E t o u w, vec 6 t u → vec 6 o w →
    Ev E (pair u w) (keyOf sis t o) (both (vec 6) (vec 6)) c 2600000 := by
  cases sis
  · exact ⟨_, fun E t o u w p p' => have : Has _ t u := ⟨p⟩; have : Has _ o w := ⟨p'⟩
      Ev.le (inferInstance : Ev E _ (t + o, t) (both (vec 6) (vec 6)) _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
  · exact ⟨_, fun E t o u w p p' => have : Has _ t u := ⟨p⟩; have : Has _ o w := ⟨p'⟩
      Ev.le (inferInstance : Ev E _ (t, t - o) (both (vec 6) (vec 6)) _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keyed_made (sis : Bool) : Made 700 fun c => ∀ E cap t o (d : Dyn cap) u u' w, vec 6 t u → vec 6 o u' → dyn d w →
    Ev E (pair (pair u u') w) (keyed sis t o d) (both (sized (2 ^ 17)) dyn) c 3000000 :=
  ⟨_, fun E cap t o d u u' w p p' q => Ev.le (Ev.caseOption (fun x => x.elim (some (keyOf sis t o).1, some (keyOf sis t o), d.2) fun _ => (none, d))
    (r' := both (sized (2 ^ 17)) dyn) (evAfter (c' := .snd) (⟨_, _, rfl, q.1, le_rfl⟩ : Ev E w d.1 _ .fst 1) rfl)
    ((ev_up ((keyOf_made sis).spec E t o u u' p p')).keep fun y g =>
      have : Has _ (keyOf sis t o) y := ⟨g⟩; have : Has _ d w := ⟨q⟩
      ev_both ((inferInstance : Ev E (pair (pair (pair u u') w) y) (some (keyOf sis t o).1) (maybe (vec 6)) _ _).encoded.as fun _ =>
        sized_le (by decide +kernel)) (inferInstance : Ev E _ (some (keyOf sis t o), d.2) dyn _ _))
    fun z => ev_both (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E _ none (sized (2 ^ 17)) (.num 0) 1) (ev_sf q)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## Responses -/
def loaded (ch : Fin cap → Fin 128 → ℕ) (ss : Fin cap → Option (Bytes × ZMod 512)) (k : Fin cap) (j : Fin 128) : ℕ :=
  ∑ i : Fin cap, if i.val ≤ k.val then (ss i).elim (lit worst) fun _ => ch i j else 0
def answered (B : ℕ) (p : Pre cap) (d : Dyn cap) (k : Fin cap) : Option (Vec 5 ℤ) :=
  if (d.2 k).isSome ∧ ∀ j, loaded p.2.2.2.2.2 d.2 k j ≤ B * 2 ^ 32 then some (p.2.2.2.2.1 k).1 else none
theorem fits_made (cap B : ℕ) [Few cap] (hB : B ≤ 2 ^ 20) : Made 300 fun c => ∀ E ch ss (k : Fin cap) w,
    both (table dues) (both (table (maybe (both (sized 514) (sized 11)))) (slotRep cap)) (ch, ss, k) w →
    Ev E w (∀ j, loaded ch ss k j ≤ B * 2 ^ 32) (sized 2) c 450000000 := by
  have s : (B * 2 ^ 32).size + 1 ≤ 54 := Nat.succ_le_succ (Nat.size_le.2 (by omega))
  have ww : wd worst = 45 := by decide +kernel
  have : Sized (.num (B * 2 ^ 32)) 54 := ⟨s⟩
  apply Exists.intro
  refine ⟨fun E ch ss k w p => ?_, ?_⟩
  · have q : both (table (table (sized 45))) (both (table (maybe (both (sized 514) (sized 11)))) (slotRep cap)) (ch, ss, k) w :=
      ⟨fun i j => ww ▸ Sub.out _ _ (p.1 i j), p.2⟩
    have : ∀ v, Ev E v (B * 2 ^ 32) (sized 54) (.num (B * 2 ^ 32)) 54 := fun v => ⟨_, _, rfl, ⟨rfl, s⟩, s⟩
    exact Ev.le ((ev_id q).once (f := fun z => ∀ j, loaded z.1 z.2.1 z.2.2 j ≤ B * 2 ^ 32) fun z => by unfold loaded; infer_instance)
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem answered_made (cap B : ℕ) [Few cap] (hB : B ≤ 2 ^ 20) : Made 600 fun c => ∀ E p d (k : Fin cap) w,
    both pre (both dyn (slotRep cap)) (p, d, k) w → Ev E w (answered B p d k) (sized (2 ^ 17)) c 451000000 :=
  ⟨_, fun E p d k w q => Ev.le ((ev_id q).once (f := fun z => answered B z.1 z.2.1 z.2.2) fun z =>
    have := (inferInstance : Ev E z.w (z.a.1.2.2.2.2.2, z.a.2.1.2, z.a.2.2) (both (table dues) (both (table (maybe (both (sized 514) (sized 11))))
      (slotRep cap))) _ _).comp ((fits_made cap B hB).spec E _ _ _)
    (Ev.encoded (r := maybe (table (sized 60))) (by unfold answered; infer_instance)).as fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## Sessions -/
theorem image_wide (b : ℕ) : Made 5000 fun c => ∀ E (A : Mat) (s : Pair) u w, mat A u → pairOf b s w →
    Ev E (pair u w) (Common.image A s) (vec 6) c (309000000 + 67584 * b) :=
  ⟨_, fun E A s u w p p' => by
    have : Has _ A u := ⟨p⟩; have : Has _ s w := ⟨p'⟩
    exact Ev.le (by unfold Common.image; infer_instance) (by norm_num [wd_eq, size_log, Cost.Steps.appSteps]; omega), Sized.out.trans (by decide +kernel)⟩
theorem commit_made : Made 10000 fun c => ∀ E cap (p : Pre cap) (k : Fin cap) (t : Vec 6 Fq) w,
    both pre (both (slotRep cap) (vec 6)) (p, k, t) w →
    Ev E w (Common.image p.1.2 (p.2.2.2.2.1 k) - scale (p.2.2.2.1 k) t) asCode c 425000000 :=
  ⟨_, fun E cap p k t w q => by
    have aA : Ev E w p.1.2 mat (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, q.1.1.2, le_rfl⟩
    have aK : Ev E w k (slotRep cap) (.comp .fst .snd) 3 := ⟨_, _, rfl, q.2.1, le_rfl⟩
    have aH := ev_at (⟨_, _, rfl, q.1.2.2.2.2.1, le_rfl⟩ : Ev E w p.2.2.2.2.1 (table (pairOf 60))
      (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11) aK
    have aC := ev_at (⟨_, _, rfl, q.1.2.2.2.1, le_rfl⟩ : Ev E w p.2.2.2.1 (table ball) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9) aK
    have aT : Ev E w t (vec 6) (.comp .snd .snd) 3 := ⟨_, _, rfl, q.2.2, le_rfl⟩
    have x := aA.via aH ((image_wide 60).spec E _ _)
    have y := aC.via aT (Cost.Steps.Fast.scaleSix.spec E _ _)
    exact ((x.via y ((subMod Common.q wd_q).spec E _ _)).store (N := 6 * 256)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable {S : Signer} [Coded S] {t : ℕ}
theorem Computes.ev {α β : Type} [Data α] [Data β] {f : α → β} (h : Computes O c f t) (x : α) :
    Ev O.library (code x) (f x) (sized (2 ^ 16)) c t := let ⟨a, k, b, e⟩ := h x; ⟨_, k, e, ⟨rfl, a⟩, b⟩
theorem Computes.two {α β γ : Type} [Data α] [Data β] [Data γ] {f : α → β → γ} {b : ℕ} (h : Computes O c (fun x : α × β => f x.1 x.2) t)
    (x : α) (y : β) (u w : Val) (p : asCode x u) (p' : sized b y w) : Ev O.library (pair u w) (f x y) (sized (2 ^ 16)) c t := by
  rw [show u = code x from p, p'.1]; exact h.ev (x, y)
def opened (S : Signer) (s : Mem S.cap) (k : Fin S.cap) (t : Vec 6 Fq) (g : ZMod 512) (o : S.Off) (mu : Bytes) : Option S.X × Mem S.cap :=
  let x := S.form (Common.image s.1.1.2 (s.1.2.2.2.2.1 k) - scale (s.1.2.2.2.1 k) t)
  (some x, s.1, (mu ++ w1Encode (S.point o x), s.1.2.2.1 k, blankSig) :: s.2.1, s.2.2.1, update s.2.2.2 k (some (mu, g)))
def core (O : Oracles) (S : Signer) (s : Mem S.cap) (k : Fin S.cap) (t : Vec 6 Fq × Vec 6 Fq) (msg : Bytes) (g : ZMod 512) (o : S.Off) :
    Prog O.Q O.R (Option S.X × Mem S.cap) := opened S s k t.2 g o <$> digest (layered O s.2.1) (.of s.1.1 t.1) msg
theorem card_update {β : Type} [DecidableEq (Fin cap)] {f : Fin cap → Option β} {k : Fin cap} (h : f k = none) (y : β) :
    #{i | (update f k (some y) i).isSome} = #{i | (f i).isSome} + 1 := by
  rw [← card_insert_of_notMem (a := k) (by simp [h])]
  congr 1; ext i
  by_cases e : i = k <;> simp [e]
/-- On ((fixed values, key), (table, state), (slot, message, rotation, offset)). -/
theorem core_made (c c' : Code) : Made (c.size + c'.size + 21000) fun d => ∀ (O : Oracles) (S : Signer) [Coded S] t,
    Computes O c S.form t → Computes O c' (fun x : S.Off × S.X => S.point x.1 x.2) t → ∀ (s : Mem S.cap) k u msg g o tbl pw dw uw,
    Tbl s.2.1.length s.2.1 tbl → pre s.1 pw → dyn s.2.2 dw → s.2.1.length ≤ #{i | (s.2.2.2 i).isSome} → both (vec 6) (vec 6) u uw →
    slotRep _ k (code k) → s.2.2.2 k = none →
    Ex O.library 0 O.port (pair (pair (pair pw uw) (pair tbl dw)) (code (k.val, msg, g, o))) (core O S s k u msg g o) (after tbl) d
      (445000000 + 2 * t + 2 * O.fix + 16200 * O.slope + 12 * (code msg).size + O.slope * (code msg).size) := by
  have : Sized c c.size := ⟨le_rfl⟩; have : Sized c' c'.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun O S _ t hf hp s k u msg g o tbl pw dw uw h1 h2 h3 h4 h5 h6 h7 => ?_, ?_⟩
  · let v := pair (pair (pair pw uw) (pair tbl dw)) (code (k.val, msg, g, o))
    have aP : Ev O.library v s.1 pre (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, h2, le_rfl⟩
    have aU : Ev O.library v u (both (vec 6) (vec 6)) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, h5, le_rfl⟩
    have aT : Ev O.library v s.2.1 values (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, h1.1, le_rfl⟩
    have aT' : Ev O.library v () (fun _ w => w = tbl) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have aP' : Ev O.library v () (fun _ w => w = pw) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have aD : Ev O.library v s.2.2 dyn (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, h3, le_rfl⟩
    have aK : Ev O.library v k (slotRep _) (.comp .fst .snd) 3 := ⟨_, _, rfl, h6, le_rfl⟩
    have aM : Ev O.library v msg (sized (code msg).size) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    have aG : Ev O.library v g (sized 11) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 :=
      ⟨_, _, rfl, ⟨rfl, (Small.out g).trans (by decide +kernel)⟩, le_rfl⟩
    have aO : Ev O.library v o asCode (.comp .snd (.comp .snd (.comp .snd .snd))) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
    have x1 := ((ev_both aP (ev_both aK (inferInstance : Ev O.library v u.2 (vec 6) _ _))).comp (commit_made.spec _ _ s.1 k u.2)).comp
      fun _ e => e ▸ hf.ev (Common.image s.1.1.2 (s.1.2.2.2.2.1 k) - scale (s.1.2.2.2.1 k) u.2)
    have d1 := Ex.from (ev_both (ev_both (inferInstance : Ev O.library v s.1.1 (both bytes32 mat) _ _) (inferInstance : Ev O.library v u.1 (vec 6) _ _))
      (ev_both aM aT)) (digest_made.spec O _ (s.1.1, u.1) msg s.2.1)
    have d2 : Ex O.library 0 O.port v (digest (layered O s.2.1) (.of s.1.1 u.1) msg) (fun mu w => sized 514 mu w ∧ mu.length = 64) _ _ :=
      ⟨(d1.out.leaves (F := fun mu => mu.length = 64) (leaves_bind (fun _ _ => leaves_bind (fun o _ => by
        change (take 64 o).length = 64; simp [take]) (leaves_all _)) (leaves_all _))).mono fun _ _ _ u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩⟩
    refine Ex.mono (Ex.mapBy (f := opened S s k u.2 g o) (r' := after tbl) d2 fun mu => (ev_up x1).keep fun xw hx => by
      have bM : Ev O.library (pair (pair v mu.w) xw) mu.a (sized 514) _ _ := ev_sf mu.ok.1
      have bH := (ev_up (ev_up aO)).via (ev_snd (v := pair v mu.w) hx) (hp.two o _)
      have bY := bM.via bH fun a b p p' => p'.1 ▸ point_made.spec O.library mu.a _ a p
      have := ev_up (u := xw) (ev_up (u := mu.w) aP); have := ev_up (u := xw) (ev_up (u := mu.w) aD)
      have := ev_up (u := xw) (ev_up (u := mu.w) aK); have := ev_up (u := xw) (ev_up (u := mu.w) aG)
      have bO : Ev O.library (pair (pair v mu.w) xw) (s.1.2.2.1 k) out256 _ _ := ev_at inferInstance inferInstance
      have bT := ev_written (ev_up (u := xw) (ev_up (u := mu.w) aT')) bY bO
      have bD : Ev O.library (pair (pair v mu.w) xw) (s.2.2.1, update s.2.2.2 k (some (mu.a, g))) dyn _ _ := inferInstance
      refine Ev.as ((codeSome (h := ev_snd hx)).two (bT.two ((ev_up (ev_up aP')).two bD))) ?_
      rintro _ ⟨_, _, rfl, p₁, _, _, rfl, rfl, _, _, rfl, rfl, p₂⟩
      have l : (mu.a ++ w1Encode (S.point o (S.form (Common.image s.1.1.2 (s.1.2.2.2.2.1 k) - scale (s.1.2.2.2.1 k) u.2)))).length = 832 := by
        simp [mu.ok.2, w1Encode_form, length_pack]
      exact ⟨sized_le (by decide) p₁, ⟨_, _, _, rfl, h1.put l _ _, h2, p₂, by
        exact (Nat.succ_le_succ h4).trans (card_update h7 (mu.a, g)).ge⟩, .inr ⟨_, _, l, rfl⟩⟩) (fun _ _ => id) ?_
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
end Cost.Short
