import Cost.Proof.Leak.Law
import Cost.Proof.Leak.Narrow
import Cost.Proof.Nilas.Tools
import Cost.Proof.Nilas.Identity
import Cost.Proof.Short.Top
import Cost.Proof.Short.Lifts
import Cost.Proof.Gyre.Gap
import Cost.Proof.Nilas.Queries
/-! # The counted bridge -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Circuit
open Cost.Gyre (hosted run_hosted)
open Cost.Nilas (ex_lib storePair code_pair code_some)
variable {O : Oracles}

def bad : Bytes ⊕ Ask → Bool := Sum.elim (fun _ => false) fun x => decide (¬ Small x)
def host (O : Oracles) : (x : Bytes ⊕ Ask) → Mem → Prog O.Q O.R (Reply x × Mem)
  | .inl y, s => (·, s) <$> O.hash y | .inr x, s => sample (hintBy x s)
def first (O : Oracles) (large : Bool) (i : Instance) : Prog O.Q O.R ((Mat × Vec 6 Fq) × Mem) :=
  (fun x : Pair × Mem => ((i.1.2, i.2 + Common.image i.1.2 x.1), x.2)) <$> sample (startBy large)
theorem first_made (h : StartCode) (large : Bool) : Made 477000 fun c => ∀ (O : Oracles) i,
    Ex lib 0 O.port (code i) (first O large i) (both (sized (2 ^ 18)) mem) c (2 ^ 46 - 2 ^ 39) :=
  ⟨_, fun O i => (Ex.mapBy (f := fun x : Pair × Mem => ((i.1.2, i.2 + Common.image i.1.2 x.1), x.2)) ((h large).spec _ _ _ _) fun y => by
    let v := pair (code i) y.w
    have t := (evAfter (v := v) (c' := .comp .snd .fst) (k := 3) (loadSix.spec lib i.2) rfl).via
      ((evAfter (v := v) (c' := .comp .snd (.comp .fst .fst)) (k := 5) (loadMat.spec lib i.1.2) rfl).via
        (⟨_, _, rfl, y.ok.1, le_rfl⟩ : Ev lib v y.a.1 (pairOf 28) (.comp .fst .snd) 3) ((Short.image_wide 28).spec _ _ _)) ((addMod Common.q wd_q).spec _ _ _)
    have a : Ev lib v (i.1.2, i.2 + Common.image i.1.2 y.a.1) asCode _ _ :=
      code_pair (⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib v i.1.2 asCode (.comp .snd (.comp .fst .fst)) 5) t.store
    exact Short.ev_both (Nilas.sized_of_code a (by
      have := size_mat i.1.2; have := size_six (i.2 + Common.image i.1.2 y.a.1); change (code i.1.2).size + (code (i.2 + Common.image i.1.2 y.a.1)).size + 1 ≤ 2 ^ 18; omega))
      (⟨_, _, rfl, y.ok.2, le_rfl⟩ : Ev lib v y.a.2 mem (.comp .snd .snd) 3)).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem small_size {x : Ask} (h : Small x) (i) : (code (x.c i)).size ≤ 5 := by
  have := h.2.2 i
  obtain e | e | e : x.c i = -1 ∨ x.c i = 0 ∨ x.c i = 1 := by rw [abs_le] at this; omega
  all_goals rw [e]; decide
theorem ask_size {x : Ask} (h : Small x) : (code (.inr x : Bytes ⊕ Ask)).size ≤ 2 ^ 11 := by
  have := Nilas.size_fn (small_size h); have := Nilas.size_nat (k := 8) (h.1.trans_lt (by decide)); have := Nilas.size_nat (k := 8) (h.2.1.trans_lt (by decide))
  change 2 + ((code x.T).size + ((code x.k).size + (code x.c).size + 1) + 1) + 1 ≤ _; omega
theorem reply_made : Made 400 fun c => ∀ E (o : Option Pair) w, maybe (pairOf 140) o w → Ev E w o (sized (2 ^ 19)) c 500000 :=
  ⟨_, fun E o w p => Ev.le (Ev.caseOption (r' := sized (2 ^ 19)) id (ev_id p) (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E w (none : Option Pair) _ (.num 0) 1) fun z =>
    have a := evAfter (v := pair w z.w) (c' := .snd) (storePair.spec E 140 z.a z.w z.ok) rfl
    Nilas.sized_of_code (code_some (a.as fun _ u => u.1)) (by
      obtain ⟨_, _, _, ⟨_, l, l'⟩, _⟩ := a.out
      have := Nilas.size_fn l; have := Nilas.size_fn l'
      change 2 + ((code z.a.1).size + (code z.a.2).size + 1) + 1 ≤ _; omega)) (by decide), Sized.out.trans (by decide +kernel)⟩
theorem host_made (h : HintCode) : Made 551000 fun c => ∀ (O : Oracles) x s w, Small x → mem s w →
    Ex lib 0 O.port (pair (code (.inr x : Bytes ⊕ Ask)) w) (sample (hintBy x s)) (both (sized (2 ^ 19)) mem) c (2 ^ 44 - 2 ^ 29) := by
  obtain ⟨d, h, s⟩ := h
  have : Sized d 550000 := ⟨s⟩
  apply Exists.intro
  refine ⟨fun O x s w sm hs => ?_, ?_⟩
  · let v := pair (code (.inr x : Bytes ⊕ Ask)) w
    have c : Ev lib v x.c ball _ _ := (⟨_, _, rfl, ⟨_, code_listed _, fun i => ⟨rfl, small_size sm i⟩⟩, le_rfl⟩ :
      Ev lib v x.c (listed (sized 5)) (.comp .snd (.comp .snd (.comp .snd .fst))) 7).load fun _ => inferInstance
    have one := Ex.from (r' := both (maybe (pairOf 140)) mem) (p := sample (hintBy x s)) (J := O.port) (c.keep fun u p =>
      (⟨pair (pair (num x.T) (pair (num x.k) u)) w, _, rfl, ⟨u, rfl, p⟩, le_rfl⟩ : Ev lib (pair v u) () (fun _ z => ∃ u, z = pair (pair (num x.T) (pair (num x.k) u)) w ∧ ball x.c u)
        (.pair (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) .snd)) (.comp .snd .fst)) 23))
      fun _ ⟨u, e, p⟩ => e ▸ h x s u w sm p hs _ _ _
    have two := Ex.mapBy (f := id) one fun y => Short.ev_both
      (evAfter (v := pair v y.w) (c' := .comp .fst .snd) (k := 3) (reply_made.spec lib y.a.1 y.w.fst y.ok.1) rfl)
      (⟨_, _, rfl, y.ok.2, le_rfl⟩ : Ev lib (pair v y.w) y.a.2 mem (.comp .snd .snd) 3)
    rw [id_map] at two
    exact two.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem hash_ex (y : Bytes) (w : Val) : Ex O.library 0 O.port (pair (code (.inl y : Bytes ⊕ Ask)) w) (O.hash y) (sized O.ρ) (.comp .ask .fst)
    (O.toll (code (.inl y : Bytes ⊕ Ask)).size + (code (.inl y : Bytes ⊕ Ask)).size + 2) :=
  ⟨Sim.ask (J := O.port) (x := .inl y) (k := .ret) (k' := fun r => .ret (r, 1 + (code (.inl y : Bytes ⊕ Ask)).size + 1)) rfl fun r u hu => .ret ⟨⟨hu, hu ▸ O.reply_fits (.inl y) r⟩, by
    change 1 + (code (.inl y : Bytes ⊕ Ask)).size + 1 + (0 + O.toll (code (.inl y : Bytes ⊕ Ask)).size) ≤ _; omega⟩⟩
instance : ∀ x, Faithful (Reply x) | .inl _ => inferInstanceAs (Faithful Out) | .inr _ => inferInstanceAs (Faithful (Option Pair))
theorem program (hs : StartCode) (hh : HintCode) (large : Bool) : ∃ N : Reduction, N.size ≤ 2 ^ 20 ∧ N.ans = .comp .ask .fst ∧ ∀ (O : Oracles) (D : Hinted Prop) v, Capped D v →
    Runs O N (uncurry D) (2 ^ 46 + v * 2 ^ 44) ∧ ∀ i : Instance, Ladder.Same ((around O N).run (uncurry D) i) ((solver large D i.1 i.2).via O.hash) := by
  let N : Reduction := ⟨(first_made hs large).code, .comp .ask .fst, (host_made hh).code, .fst⟩
  refine ⟨N, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out le_rfl) Sized.out) le_rfl).trans (show 477000 + 3 + 551000 + 1 ≤ _ by decide), rfl, fun O D v hD => ?_⟩
  have C : Certified O.library 0 N (fun x : {x // bad x = false} => x.1.isLeft) (hosted (first O large) (fun x => host O x.1) fun a _ => pure a) (low O)
      (fun k s t => k = 0 ∧ mem s t) (2 ^ 18) (2 ^ 46 - 2 ^ 38) (2 ^ 19 + O.ρ) (fun y => O.toll (code y.1).size + 2 * (code y.1).size + 2)
      (fun y => 2 ^ 44 - 2 ^ 29 + (code y.1).size) fun _ => 5 := ⟨
    fun i hi => (lifted ((ex_lib O).2 ((first_made hs large).spec O i)).out).mono fun y z j ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨sized_le (by omega) h1, 0, ⟨rfl, h2⟩, by omega⟩,
    by
      rintro ⟨y | y, hb⟩ s t k hy hS
      · exact lifted ((hash_ex y t).out.left (·, s) fun r z j ⟨u, u'⟩ => ⟨sized_le (Nat.le_add_left _ _) u, rfl, by
          change z.2 + (code (.inl y : Bytes ⊕ Ask)).size + j ≤ O.toll (code (.inl y : Bytes ⊕ Ask)).size + 2 * (code (.inl y : Bytes ⊕ Ask)).size + 2; omega⟩)
      · exact Bool.noConfusion hy,
    by
      rintro ⟨y | y, hb⟩ s t k hy hS
      · exact absurd rfl hy
      · exact (lifted ((ex_lib O).2 ((host_made hh).spec O y s t (by simpa [bad] using hb) hS.2)).out).mono fun r z j ⟨⟨h1, h2⟩, h3⟩ =>
          ⟨sized_le (Nat.le_add_right _ _) h1, 0, ⟨rfl, h2⟩, by
            change z.2 + (code (.inr y : Bytes ⊕ Ask)).size + j + 0 ≤ 2 ^ 44 - 2 ^ 29 + (code (.inr y : Bytes ⊕ Ask)).size + k; omega⟩,
    fun (a : Prop) s t k hS => .ret ⟨rfl, by
      have : (code a).size ≤ 2 := Cost.Small.out a
      change 1 + (code a).size + (code a).size + 0 ≤ 5 + k; omega⟩⟩
  have nb (i : Mat × Vec 6 Fq) : Law.Calls bad (uncurry D i) 0 := (hD i.1 i.2).2
  have H := C.sound (A := fun i => narrow bad (uncurry D i)) (N := v * 2 ^ 44 + 5) Lands.rfl (fun z => z.elim) (fun z => z.elim) fun i =>
    narrow_charged (o := Sum.isLeft) (fee := fun y => 2 ^ 44 - 2 ^ 29 + (code y).size) (nb i) (Charged.of_calls (bad := bad) (fun y hy hb => by
      rcases y with y | y
      · exact absurd rfl hy
      · have := ask_size (x := y) (by simpa [bad] using hb); change 2 ^ 44 - 2 ^ 29 + (code (.inr y : Bytes ⊕ Ask)).size ≤ 2 ^ 44; omega)
      ((show (fun x : Bytes ⊕ Ask => !x.isLeft) = Sum.isRight from funext fun | .inl _ | .inr _ => rfl) ▸ (hD i.1 i.2).1) (nb i) (spends_mono (fun _ _ => le_rfl) (Short.spends_of_leaves (Hop.leaves_true _))))
  have passes (t : Val) : Passes O N t := ⟨fun y hy => by
      obtain y | y := y
      · exact ((hash_ex y t).out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ => ⟨by beta_reduce; omega, ⟨a, p.1.symm⟩, p.2⟩
      · exact Bool.noConfusion hy,
    fun L a u x hx => Nilas.wired_of rfl rfl (lays_free lays_fst (Nilas.lays_called hx)) fun d => by omega⟩
  refine ⟨⟨costs_mono (fun i hi => Ends.mono (fun r m u => ⟨u.1, u.2.1, narrow_own (nb _) u.2.2⟩) (H.1 _ (fun k s t _ _ => passes t) i hi)) (by omega),
    N.pointwise_below Sum.isLeft (m := anyCall) (inferInstance : Cost.Plain anyCall (.comp .ask .fst) 1) (show (Code.comp .ask .fst).simple by decide)⟩, fun i => ?_⟩
  have h := H.2 i (size_instance i)
  rw [zero_mul, run_hosted] at h
  let L := around O N
  have e₂ : Alike ((N.layer O.library (fun x : {x // bad x = false} => x.1.isLeft) : Layer _ _ Prop Instance O.R Prop).run (fun i => narrow bad (uncurry D i)) i)
      (L.run (uncurry D) i) := ((Alike.bind_right (L.first i) fun y => (narrow_serve L.host y.2 (nb y.1)).bind_left (fun r => L.last r.1 r.2)).serve_left
      (keeps L.ν) fun _ => none).fmap Prod.fst
  refine .trans (fun σ g s => (e₂.lawWith_eq g s).symm) ((same_of_close h).symm.trans (.trans (fun σ g s =>
    (Alike.bind_right (first O large i) fun y => (narrow_serve (host O) y.2 (nb y.1)).bind_left fun r => pure r.1).lawWith_eq g s) (.of_eq ?_)))
  refine .trans (bind_bind ..) (congrArg (Prog.draw _) (funext fun x => ?_))
  change _ = (Flurry.beside hintBy (D i.1.2 (i.2 + Common.image i.1.2 x.1)) x.2).via O.hash
  rw [beside_eq]
  refine .trans ?_ ((Common.via_map ..).trans (congrArg _ (Common.via_serve ..))).symm
  exact congrArg (Prog.bind · _) (congrArg (Prog.serve · _ _) (funext₂ fun | .inl _, _ => rfl | .inr _, _ => rfl))
theorem bridged_of (law : ∀ large {D : Hinted Prop} {v : ℕ}, Capped D v → v ≤ 2 ^ 64 →
      (∀ A t, Keeps (machine large) (1 / 2 ^ 26) (D A t) (fun _ => none) (machine large).first) →
      |World.rom.mlwe65 ((machine large).onGrid (grid large) D) - World.rom.mlwe65 (solver large D)| ≤ (v + 1) / 2 ^ 490)
    (hs : StartCode) (hh : HintCode) : Bridged := fun large => by
  obtain ⟨N, s, a, h⟩ := program hs hh large
  refine ⟨N, s, a, fun O D v hD => ⟨(h O D v hD).1, fun hv hk ν => ?_⟩⟩
  have e : solved O N D ν = World.rom.mlwe65 (solver large D) :=
    (mlwe_same (W := .romWith ν) fun a t => (h O D v hD).2 (a, t)).trans (Short.mlwe_hash ν _).symm
  have one : |World.rom.mlwe65 ((machine large).toMlwe D) - solved O N D ν| ≤ inexact v := by
    rw [e]; exact (abs_sub_le _ _ _).trans (add_le_add (grid_near' large (fun A t => (hD A t).1) hk) (law large hD hv hk))
  refine ⟨one, (Flurry.bridge _ (machine_fits large) D v fun A t => (hD A t).1).trans (mul_le_mul_of_nonneg_left ?_ (by unfold rounding splitting; positivity))⟩
  linarith [(abs_le.1 one).2]
theorem lifts_of (h : Superposed.Row) : Lifts := fun O N A T j q d k i g hA hM => by
  have H := h (Mat × Vec 6 Fq) (Bytes ⊕ Ask) Prop Instance O.Q Prop Reply O.R O.library N Sum.isLeft (fun _ => true) 1 i A j q d k hA (pointwise_wider hM.2)
  refine ⟨H.1, ?_, Superposed.unrolls_below hA hM.2 hM.1 (size_instance i) g⟩
  have := H.2 O.ρ _ _ T _ hM.1 (size_instance i) (fun _ => true) O.g g fun z _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rwa [one_mul] at this
end Cost.Leak
