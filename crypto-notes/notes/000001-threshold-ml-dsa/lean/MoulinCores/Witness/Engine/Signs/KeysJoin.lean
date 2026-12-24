import MoulinCores.Witness.Engine.Signs.KeysSigns
import MoulinCores.Witness.Engine.Signs.Common

/-! # Second kind on keys: from the set-up to a signature beside random oracles

The proof takes a constant `H`, under which each short response verifies. `Signs/Each` has the form for each `H` and each key that fit. -/
noncomputable section
namespace MoulinCores.Run.Signs.Keys
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Run.Honest MoulinCores.Honest
open SeedEngine.Specified.Witness (book via_none)
open Run.Keyed (Later Home)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {L : Later K} {B σ α : Type} {RB : B → Type} {c : p.Crew}
  {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key : Key}

/-! ## Moves before the message -/
/-- The steps after the message. -/
def isLate : Bytes ⊕ F.Turn (K.Post B) → Bool | .inr (.late ..) => true | _ => false
theorem passing : Passing K (K.barring B RB L.own).pass := fun z hz => by cases z <;> first | rfl | cases hz
section Host
variable {h : (z : K.Port B) → σ → PMF (z.Ans RB × σ)}
theorem step_early (x : Bytes ⊕ F.Turn (K.Post B)) (hx : isLate x = false) (s : Home L) (u : σ) : lawWith (step L ν N H T h key) (lift K x) (s, u) =
    (stepWith ν N H T (portsWith K (K.barring B RB L.own).pass) h key x (s.toHome, u)).map fun r => (r.1, { s with toHome := r.2.1 }, r.2.2) := by
  have e {γ : Type} {φ : (z : (K.Port B ⊕ Bytes) ⊕ Wire.Table F.rings) → Keyed.Code B RB L (Two (Two (Port.Ans RB) fun _ => Out) Wire.Table.Val z)}
      (h₁ : ∀ c, φ (.inl (.inl c)) = Keyed.outer L (call c))
      (h₂ : ∀ z, φ (.inl (.inr z)) = Frame.hashed z) (h₃ : ∀ z, φ (.inr z) = Wire.look z) (m : F.Code (K.Port B) (Port.Ans RB) γ) :
      plain L H T (m.via φ) = plainOn H T m := by
    rw [plain, plainOn, via_via, via_via, plainOn]
    congr 1; funext z
    rcases z with (z | z) | z
    exacts [by rw [h₁]; rfl, by rw [h₂]; rfl, by rw [h₃]; rfl]
  rcases x with z | x
  · rw [lift, ask, lawWith_call, show stepWith ν N H T (portsWith K (K.barring B RB L.own).pass) h key (.inl z) (s.toHome, u) =
      .pure (H z, s.toHome, u) from PMF.pure_map .., PMF.pure_map]
    exact PMF.pure_map ..
  rw [lift, ask, lawWith_call, step_turn, stepWith_turn, PMF.map_comp]
  cases x <;> first | cases hx | skip
  all_goals
    simp only [Keyed.turn]
    erw [plain_map, e (fun _ => rfl) (fun _ => rfl) fun _ => rfl, lawWith_map, PMF.map_comp]
    rfl
theorem law_lift (m : K.Player B RB α) (hm : m.Calls isLate 0) (s : Home L) (u : σ) : lawWith (step L ν N H T h key) (m.via (lift K)) (s, u) =
    (lawWith (stepWith ν N H T (portsWith K (K.barring B RB L.own).pass) h key) m (s.toHome, u)).map fun r => (r.1, { s with toHome := r.2.1 }, r.2.2) := by
  induction m generalizing s u with
  | ret a => exact (PMF.pure_map (fun r : α × F.Home ∅ C' × σ => (r.1, ({ s with toHome := r.2.1 } : Home L), r.2.2)) (a, s.toHome, u)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hm b) s u)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have z₀ : isLate z = false := by have := hm.1; revert this; cases isLate z <;> simp
    refine (lawWith_seq (p := lift K z) ..).trans ?_
    rw [step_early z z₀, PMF.bind_map]
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hm.2 r.1) _ r.2.2)
/-- A signature under fixed functions is a possible result beside random oracles. -/
theorem mem_signing {P : Keyed.Player K B RB (Option Sig)} {msg u} (hk : key ∈ (ideal Stock.key).support) {r sg}
    (hr : r ∈ (lawWith (step L ν N H T h key) P ({}, u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msg ∈ r.2.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith h (signing L ν N T P msg) u).support := by
  have eq {γ : Type} (m : Keyed.Code B RB L γ) : (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plainOn H T m := by
    rw [via_via, plainOn]; congr 1; funext x
    rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
  rw [signing, lawWith_via]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [eq, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    simp only [step, under, plain, lawWith_via]
    cases x <;> simp only [plainOn, lawWith_via]
    · rfl
    · congr 2; funext y t; congr 1; funext w t'; cases w <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, via_accepts', Frame.hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)
end Host
theorem early_forM {ι : Type} {f : ι → K.Player B RB Unit} (e : ∀ i, (f i).Calls isLate 0) (l : List ι) : (l.forM f).Calls isLate 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => exact .bind (a := 0) (b := 0) (e i) fun _ => ih
theorem early_foldlM {ι : Type} {f : α → ι → K.Player B RB α} (e : ∀ a i, (f a i).Calls isLate 0) (l : List ι) (a : α) : (l.foldlM f a).Calls isLate 0 := by
  induction l generalizing a with
  | nil => trivial
  | cons i l ih => rw [List.foldlM_cons]; exact .bind (a := 0) (b := 0) (e a i) ih
theorem early_prepare (write wrap lead back g) : (prepare (B := B) (RB := RB) K X c write wrap lead back g).Calls isLate 0 := by
  have one (k n g) : (batch (B := B) (RB := RB) K X c write wrap lead back k n g).Calls isLate 0 :=
    .bind (a := 0) (b := 0) (early_foldlM (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _) fun _ =>
      .bind (a := 0) (b := 0) (early_foldlM (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _) fun _ =>
      .bind (a := 0) (b := 0) (via_none (fun z => by
        cases z
        case hash => exact via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _
        all_goals first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ =>
      .bind (a := 0) (b := 0) (early_forM (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ => trivial
  exact .bind (a := 0) (b := 0) (one ..) fun _ => .bind (a := 0) (b := 0) (one ..) fun _ => (one ..).map

/-! ## Layer keys and streams of releases -/
variable {chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ} {pre : Prog B RB Unit} {run : K.setup.H → K.setup.Id} {h : (z : K.hash.Raw) → K.hash.Ans z}
  {val : K.streams.short.Streams} (Z : Hosted K X chance pre run h val)
variable (h val) in
/-- The stream under a key and a label of another step. -/
def streamAt (a : (F.setting ∅ C').KeyName) (y : K.streams.Other) : K.streams.long.Out y := K.streams.lengthened (book h) (.inr (a, y)) (val (.inr (a, y)))
variable (L h val) in
/-- The party holds its layer keys. -/
def Derived (j : p.Party) (o : Option (p.Party → L.Key)) : Prop := ∃ κ, o = some κ ∧ ∀ i, i ≠ j → κ i = L.cut (streamAt h val (.inr (.inl s(j, i))) L.label)
theorem law_derive (many : 1 < p.N) (j x) : ∃ o, Derived L h val j o ∧ lawWith Z.host (L.derive j) (Z.at' x) = .pure (o, Z.at' x) := by
  have has (i) (hi : i ≠ j) : Has (G := F.setting ∅ C') j (.inr (.inl s(j, i))) := ⟨Sym2.mem_mk_left .., fun e => hi (Sym2.mk_isDiag_iff.1 e).symm⟩
  rw [Frame.Supply.Layer.derive, lawWith_seq, Wire.Witness.Run.lawWith_each_pure _ _ _ _ fun i => Z.stream j _ _ x, PMF.pure_bind, lawWith_pure]
  refine ⟨_, ⟨_, if_pos ⟨many, fun i hi => ?_⟩, fun i hi => ?_⟩, rfl⟩ <;> simp only [if_pos (has i hi)] <;> rfl
theorem law_derives (many : 1 < p.N) (x) (l : List p.Party) (s : Home L) (i : ∀ j, s.keys j = none ∨ Derived L h val j (s.keys j)) : ∃ ks,
    (∀ j, j ∈ l ∨ Derived L h val j (s.keys j) → Derived L h val j (ks j)) ∧
    lawWith (step L ν N H T Z.host key) (l.forM fun j => do let _ ← ask K (.inr (.inr j))) (s, Z.at' x) = .pure ((), { s with keys := ks }, Z.at' x) := by
  induction l generalizing s with
  | nil => exact ⟨s.keys, fun j hj => hj.resolve_left List.not_mem_nil, rfl⟩
  | cons j l ih =>
    obtain ⟨ks, b, a, e⟩ : ∃ ks b, (Derived L h val j (ks j) ∧ ∀ i, i ≠ j → ks i = s.keys i) ∧
        step L ν N H T Z.host key (.inr (.inr j)) (s, Z.at' x) = .pure (b, { s with keys := ks }, Z.at' x) := by
      rw [step_turn, Keyed.turn]
      split_ifs with z
      · obtain ⟨o, d, e⟩ := law_derive (L := L) Z many j x
        rw [plain_map, plain_outer, lawWith_map, e, PMF.pure_map, PMF.pure_map]
        exact ⟨_, _, ⟨by rwa [update_self], fun i hi => update_of_ne hi ..⟩, rfl⟩
      · exact ⟨s.keys, True, ⟨(i j).resolve_left z, fun _ _ => rfl⟩, PMF.pure_map ..⟩
    obtain ⟨ks', d, e'⟩ := ih { s with keys := ks } fun l => by
      by_cases z : l = j
      exacts [.inr (z ▸ a.1), by rw [show ({ s with keys := ks } : Home L).keys l = _ from a.2 l z]; exact i l]
    refine ⟨ks', fun l' hl => d l' ?_, ?_⟩
    · by_cases z : l' = j
      · exact .inr (z ▸ a.1)
      · exact hl.imp (fun m => (List.mem_cons.1 m).resolve_left z) fun m => by rwa [show ({ s with keys := ks } : Home L).keys l' = _ from a.2 l' z]
    · refine (lawWith_seq ..).trans ?_
      rw [lawWith_seq, ask, lawWith_call, e, PMF.pure_bind, lawWith_pure, PMF.pure_bind]
      exact e'

theorem signs_on (ch : Chooses) (parts : Parts) (point : Point) {write wrap lead back z d a₀ τ} {ε : ℝ} (g : F.Dg) (msg : Bytes)
    (fit : Fits K X c write wrap lead back z N d a₀ τ run) (bare : F.tagged = false) (hR : F.rings.Ok ε) (many : 1 < p.N) (ground : Grounded K X chance pre run) :
    0 < chance (signing L d.draw N T (coordinator c K X write wrap lead back a₀ pre run g msg) msg) := by
  obtain ⟨key, hkey, o, gk, ho⟩ := exists_key
  obtain ⟨h, val, Z, ready⟩ := prepared (H := fun _ => o) (key := key) (msg := msg) ch parts point fit bare ground g gk ho
  obtain ⟨r, hr, x, V, hd, ex, rd, pass, dg, hdg⟩ := ready _ T (passing (L := L))
  obtain ⟨ks, dk, ek⟩ := law_derives (ν := d.draw) (N := N) (H := fun _ => o) (T := T) (key := key) Z many Z.start univ.toList ({} : Home L) fun _ => .inl rfl
  obtain ⟨u, hu⟩ := (lawWith (step L d.draw N (fun _ => o) T Z.host key) (((afterAt c 2 key.pub msg (leadOf a₀ r.1)).via (lateOn _ _)).via (lift K))
    ({ toHome := r.2.1, keys := ks }, r.2.2)).support_nonempty
  obtain ⟨sg, out⟩ := signsAt (k := fun a => L.cut (streamAt h val (.inr (.inl a)) L.label)) (dg := dg) (str := fun U e => streamAt h val (.inl U) (L.release e))
    (s := { toHome := r.2.1, keys := ks }) msg fit.joined.profile hR fit.room.2.1 fit.room.2.2 gk.2.2 rd
    (fun j hj => ⟨dk j (.inl (mem_toList.2 (mem_univ j))), hdg j hj⟩) (fun j U e hU => by
      rw [ex, Z.stream, if_pos (show Has (G := F.setting ∅ C') j (.inl U) from hU)]; rfl) u hu
  refine Z.pos _ ⟨_, mem_signing (T := T) (r := u) hkey ?_ (out pass) pass.2.2.2 sg⟩
  refine mem_lawWith_seq.2 ⟨((), {}, Z.at' Z.start), ?_, mem_lawWith_seq.2 ⟨((), { keys := ks }, Z.at' Z.start), ?_, mem_lawWith_seq.2 ⟨(some key.pub,
    { toHome := { desk := { book := { key := some key.pub, keyed := True } } }, keys := ks }, Z.at' { Z.start with store := keyStore F C' key }), ?_,
    mem_lawWith_seq.2 ⟨(r.1, { toHome := r.2.1, keys := ks }, r.2.2), ?_, hu⟩⟩⟩⟩
  · rw [law_lift (setUp K pre run) (via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, setUp_ends Z passing _, rfl⟩
  · exact ek ▸ (PMF.mem_support_pure_iff ..).2 rfl
  · have := step_early (L := L) (ν := d.draw) (N := N) (H := fun _ => o) (T := T) (key := key) (h := Z.host) (.inr (.key default 0)) rfl { keys := ks } (Z.at' Z.start)
    erw [key_step Z gk.2.2, PMF.pure_map] at this
    exact this ▸ (PMF.mem_support_pure_iff ..).2 rfl
  · rw [law_lift _ (early_prepare ..)]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩

theorem signs_of (staged : Staged) (ch : Chooses) (parts : Parts) (point : Point) : SignsKeyed := by
  intro p F C' K X L c write wrap lead back z N d a₀ τ run ε g msg T fit bare hR many
  obtain ⟨deal, kem⟩ := staged p F C' K X τ run ⟨⟨0, by omega⟩⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => signs_on ch parts point g msg fit bare hR many (deal D), fun W D l => signs_on ch parts point g msg fit bare hR many (kem W D l)⟩

end MoulinCores.Run.Signs.Keys
