import MoulinCores.Witness.Engine.Signs.Claims
import MoulinCores.Witness.Engine.Signs.Second
import MoulinCores.Witness.Engine.Signs.KeysJoin
import MoulinCores.Witness.Engine.Signs.Staged
import MoulinCores.Witness.Engine.Signs.Chooses
import MoulinCores.Witness.Engine.Signs.Batch
import MoulinCores.Witness.Engine.Signs.Point
import MoulinCores.Witness.Engine.Signs.FirstAfter
import MoulinCores.Witness.Engine.Signs.FirstJoin
import MoulinCores.Witness.Engine.Signs.FirstKeysAfter
import MoulinCores.Witness.Engine.Signs.FirstKeysJoin

/-! # Honest runs sign under each hash and each key that fit

In `Signs/Claims` the hash `H` and the key are random, so a positive chance can come from them (`Signs/Guess`). Here both are given, and so are the oracles after the
batches. The runs, the hosts and the other premises are those of `Signs/Claims`. The key is short and passes its test, and `H` gives an admitted challenge at a
zero top. The chance is over the draws of the set-up, of the engine's hash and of the honest parties.

**Limits.** One point shows each claim, with a zero nonce and a zero top, so no rate follows. The four games are written again with these values fixed, and no
claim ties them to the games of the bounds. No control shows that a wrong short response fails these claims.

A guess drawn at random meets these claims too, and so does a response that is off by a term that is zero at the point. The premises are shown met only on the
provisions of `provided_second` and `provided_first` and the supplies of `row_second` and
`row_first`, where by reading the bound is void. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open SeedEngine.Setting (Has)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {B : Type} {RB : B → Type}
  (H : Bytes → Out) (key : Key) (ν : Vec 5 Short → PMF Pair) (N : Counts) (msg : Bytes)

/-- The key is short and passes its test, and the challenge at a zero top is admitted. -/
def Suits : Prop := (size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1) ∧ Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))
/-- The output is a signature that the stock verifier accepts under `H`, and the message counts as signed. -/
def Accepted (σ : Option Sig) (b : Book p) : Prop := ∃ sg, σ = some sg ∧ Valid H key.pub.pk msg sg ∧ msg ∈ b.signed

variable (K) in
/-- The run of `second`, under given functions and a given key. -/
def secondAt (T : (z : Wire.Table F.rings) → z.Val) (P : K.Player B RB (Option Sig)) : Prog (K.Port B) (Port.Ans RB) Prop := plainOn H T do
  let (σ, s) ← P.serve (σ := F.Home ∅ C') (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => Frame.turnWith ν N (K.ports B RB) key x s) {}
  pure (Accepted H key msg σ s.desk.book)
variable (K) in
open Run.First in
/-- The run of `first`, in the same way. -/
def firstAt (T : (z : Wire.First.Table F.rings) → z.Val) (P : Supplied.Caller K B RB (Option Sig)) : Prog (K.Port B) (Port.Ans RB) Prop := First.plain H T do
  let (σ, s) ← P.serve (σ := Home F ∅ C') (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel N ν (Supplied.ports K B RB) key x s) {}
  pure (Accepted H key msg σ s.base.desk.book)
open Run.Keyed in
/-- The run of `secondKeyed`, in the same way. -/
def secondKeyedAt (T : (z : Wire.Table F.rings) → z.Val) (L : Later K) (P : Player K B RB (Option Sig)) : Prog (K.Port B) (Port.Ans RB) Prop := Keys.plain L H T do
  let (σ, s) ← P.serve (σ := Home L) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn L ν N key x s) {}
  pure (Accepted H key msg σ s.desk.book)
open Run.First Run.First.Keyed in
/-- The run of `firstKeyed`, in the same way. -/
def firstKeyedAt (T : (z : Wire.First.Table F.rings) → z.Val) (L : Later K) (P : Caller K B RB (Option Sig)) : Prog (K.Port B) (Port.Ans RB) Prop :=
  FirstKeys.plain L H T do
    let (σ, s) ← P.serve (σ := Home L) (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel L ν N key x s) {}
    pure (Accepted H key msg σ s.base.desk.book)

/-- **`InSecond` under each hash and key that suit.** -/
def EachSecond : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (c : p.Crew) write wrap lead back
  z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) T H key, Fits K X c write wrap lead back z N d a₀ τ run → F.tagged = false → F.rings.Ok ε → Suits H key msg →
  Possible K X τ run fun _ _ pre => secondAt K H key d.draw N msg T (coordinator K X c write wrap lead back a₀ pre run g msg)
/-- **`InFirst` under each hash and key that suit.** -/
def EachFirst : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C')
  (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (χ : F.Weights) (g : F.Dg) (msg : Bytes) T H key, Fits K X c write wrap lead back z N d a₀ τ run →
  Run.First.Tagged panel X z.k → Wire.First.Ok F.rings panel ε → Run.First.Honest.Zero χ → Gives χ (some T) → Suits H key msg →
  Possible K X τ run fun _ _ pre => firstAt panel K H key d.draw N msg T (First.coordinator panel c K X write wrap lead back χ a₀ pre run g msg)
/-- **`InSecondKeyed` under each hash and key that suit.** -/
def EachSecondKeyed : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (L : Run.Keyed.Later K) (c : p.Crew)
  write wrap lead back z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) T H key, Fits K X c write wrap lead back z N d a₀ τ run → F.tagged = false →
  F.rings.Ok ε → 1 < p.N → Suits H key msg →
  Possible K X τ run fun _ _ pre => secondKeyedAt H key d.draw N msg T L (Keys.coordinator c K X write wrap lead back a₀ pre run g msg)
/-- **`InFirstKeyed` under each hash and key that suit.** -/
def EachFirstKeyed : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C')
  (L : Run.First.Keyed.Later K) (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (χ : F.Weights) (g : F.Dg) (msg : Bytes) T H key,
  Fits K X c write wrap lead back z N d a₀ τ run → Run.First.Tagged panel X z.k → Wire.First.Ok F.rings panel ε → Run.First.Honest.Zero χ → Gives χ (some T) →
  1 < p.N → Suits H key msg →
  Possible K X τ run fun _ _ pre => firstKeyedAt panel H key d.draw N msg T L (FirstKeys.coordinator panel c K X write wrap lead back χ a₀ pre run g msg)

/-- A key in the support of the dealer and a hash suit each message. -/
theorem suits_met : ∃ key ∈ (ideal Stock.key).support, ∃ H, ∀ msg, Suits H key msg :=
  let ⟨key, hk, o, gk, ho⟩ := exists_key
  ⟨key, hk, fun _ => o, fun _ => ⟨gk, ho⟩⟩

theorem eachSecond : EachSecond := by
  intro p F C' K X c write wrap lead back z N d a₀ τ run ε g msg T H key fit bare hR ⟨gk, ho⟩
  have one {B : Type} {RB : B → Type} {chance} {pre : Prog B RB Unit} (ground : Grounded K X chance pre run) :
      0 < chance (secondAt K H key d.draw N msg T (coordinator K X c write wrap lead back a₀ pre run g msg)) := by
    obtain ⟨h, val, Z, prep⟩ := prepared (H := H) (msg := msg) chooses parts point fit bare ground g gk ho
    have hp : Passing K fun z : K.Post B => call (R := Port.Ans RB) z.port := fun _ _ => rfl
    obtain ⟨r, hr, x, V, hd, -, ready, pass, -⟩ := prep _ T hp
    obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (stepOn N H T (K.ports B RB) Z.host key)
      ((afterAt c 2 key.pub msg (leadOf a₀ r.1)).via (lateOn _ _)) r.2)
    obtain ⟨sg, -, out⟩ := signsAt p F C' c N _ T _ _ _ _ _ _ _ Z.host key msg ε 2 none hd r.2.1 r.2.2 V _ fit.joined.profile hR
      (.inl ⟨rfl, rfl, fit.room.2.1⟩) fit.room.2.2 gk.2.2 ready u hu
    have mem : u ∈ (lawWith (stepWith d.draw N H T (K.ports B RB) Z.host key) (coordinator K X c write wrap lead back a₀ pre run g msg) ({}, Z.first)).support := by
      refine mem_lawWith_seq.2 ⟨_, setUp_ends Z hp _, mem_lawWith_seq.2 ⟨(some key.pub, _), ?_, mem_lawWith_seq.2 ⟨r, hr, ?_⟩⟩⟩
      · rw [act, askOn, lawWith_call]
        exact (key_step Z gk.2.2).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl
      · rw [late_eq]; exact hu
    refine Z.pos _ ⟨u.2.2, ?_⟩
    rw [secondAt, plainOn, via_bind, mem_lawWith_seq]
    refine ⟨((u.1, u.2.1), u.2.2), ?_, mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨_, out pass, pass.2.2.2, sg⟩).symm)⟩
    rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨u, ?_, rfl⟩
    convert mem using 3
    funext x s
    cases x <;> rfl
  obtain ⟨a, b⟩ := staged p F C' K X τ run ⟨lead⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => one (a D), fun W D h => one (b W D h)⟩

open Run.First in
theorem eachFirst : EachFirst := by
  intro p F panel C' K X c write wrap lead back z N d a₀ τ run ε χ g msg T H key fit tg hR hχ hT ⟨gk, ho⟩
  have hT := hT T rfl
  have one {B : Type} {RB : B → Type} {chance} {pre : Prog B RB Unit} (ground : Grounded K X chance pre run) :
      0 < chance (firstAt panel K H key d.draw N msg T (First.coordinator panel c K X write wrap lead back χ a₀ pre run g msg)) := by
    obtain ⟨h, val, Z, all⟩ := First.ready (H := H) (msg := msg) chooses parts point fit tg hχ ground g gk ho
    obtain ⟨r, hr, e, x, V, hd, e₁, -, rdy, pass, -⟩ :=
      all (fun z => call (R := Port.Ans RB) z.port) T _ _ _ _ _ _ _ (fun _ _ => rfl) hT (First.over_plain Z _) {} rfl trivial
    obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (First.step panel d.draw N H T (Supplied.ports K B RB) Z.host key)
      ((First.after panel c key.pub msg (leadOf a₀ e)).via (First.late _ _)) r.2)
    obtain ⟨sg, out⟩ := First.signsAt p F panel C' c _ N _ T _ _ _ _ _ _ _ _ key χ msg ε hd r.2.1 r.2.2 V _ fit.joined.profile fit.joined.frame tg.2.1 hR hχ hT
      fit.room.2.1 fit.room.2.2 gk.1 gk.2.1 gk.2.2 rdy u hu
    have mem : u ∈ (lawWith (First.step panel d.draw N H T (Supplied.ports K B RB) Z.host key)
        (First.coordinator panel c K X write wrap lead back χ a₀ pre run g msg) ({}, Z.first)).support := mem_lawWith_seq.2 ⟨r, hr, by rw [e₁]; exact hu⟩
    refine Z.pos _ ⟨u.2.2, ?_⟩
    rw [firstAt, First.plain, via_bind, mem_lawWith_seq]
    refine ⟨((u.1, u.2.1), u.2.2), ?_, mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨_, out pass, pass.2.2.2, sg⟩).symm)⟩
    rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨u, ?_, rfl⟩
    convert mem using 3
    funext x s
    cases x <;> rfl
  obtain ⟨a, b⟩ := staged p F C' K X τ run ⟨lead⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => one (a D), fun W D h => one (b W D h)⟩

open Keys Run.Keyed in
theorem eachSecondKeyed : EachSecondKeyed := by
  intro p F C' K X L c write wrap lead back z N d a₀ τ run ε g msg T H key fit bare hR many ⟨gk, ho⟩
  have one {B : Type} {RB : B → Type} {chance} {pre : Prog B RB Unit} (ground : Grounded K X chance pre run) :
      0 < chance (secondKeyedAt H key d.draw N msg T L (Keys.coordinator c K X write wrap lead back a₀ pre run g msg)) := by
    obtain ⟨h, val, Z, ready⟩ := prepared (H := H) (key := key) (msg := msg) chooses parts point fit bare ground g gk ho
    obtain ⟨r, hr, x, V, hd, ex, rd, pass, dg, hdg⟩ := ready _ T (passing (L := L))
    obtain ⟨ks, dk, ek⟩ := law_derives (ν := d.draw) (N := N) (H := H) (T := T) (key := key) Z many Z.start univ.toList ({} : Home L) fun _ => .inl rfl
    obtain ⟨u, hu⟩ := (lawWith (Keys.step L d.draw N H T Z.host key) (((afterAt c 2 key.pub msg (leadOf a₀ r.1)).via (lateOn _ _)).via (Keys.lift K))
      ({ toHome := r.2.1, keys := ks }, r.2.2)).support_nonempty
    obtain ⟨sg, out⟩ := Keys.signsAt (k := fun a => L.cut (streamAt h val (.inr (.inl a)) L.label)) (dg := dg)
      (str := fun U e => streamAt h val (.inl U) (L.release e)) (s := { toHome := r.2.1, keys := ks }) msg fit.joined.profile hR fit.room.2.1 fit.room.2.2 gk.2.2 rd
      (fun j hj => ⟨dk j (.inl (mem_toList.2 (mem_univ j))), hdg j hj⟩) (fun j U e hU => by
        rw [ex, Z.stream, if_pos (show Has (G := F.setting ∅ C') j (.inl U) from hU)]; rfl) u hu
    have mem : u ∈ (lawWith (Keys.step L d.draw N H T Z.host key) (Keys.coordinator c K X write wrap lead back a₀ pre run g msg) ({}, Z.first)).support := by
      refine mem_lawWith_seq.2 ⟨((), {}, Z.at' Z.start), ?_, mem_lawWith_seq.2 ⟨((), { keys := ks }, Z.at' Z.start), ?_, mem_lawWith_seq.2 ⟨(some key.pub,
        { toHome := { desk := { book := { key := some key.pub, keyed := True } } }, keys := ks }, Z.at' { Z.start with store := keyStore F C' key }), ?_,
        mem_lawWith_seq.2 ⟨(r.1, { toHome := r.2.1, keys := ks }, r.2.2), ?_, hu⟩⟩⟩⟩
      · rw [law_lift (setUp K pre run) (Specified.Witness.via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, setUp_ends Z passing _, rfl⟩
      · exact ek ▸ (PMF.mem_support_pure_iff ..).2 rfl
      · have := step_early (L := L) (ν := d.draw) (N := N) (H := H) (T := T) (key := key) (h := Z.host) (.inr (.key default 0)) rfl { keys := ks } (Z.at' Z.start)
        erw [key_step Z gk.2.2, PMF.pure_map] at this
        exact this ▸ (PMF.mem_support_pure_iff ..).2 rfl
      · rw [law_lift _ (early_prepare ..)]
        exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
    refine Z.pos _ ⟨u.2.2, ?_⟩
    rw [secondKeyedAt, Keys.plain_bind, mem_lawWith_seq]
    refine ⟨((u.1, u.2.1), u.2.2), ?_, mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨_, out pass, pass.2.2.2, sg⟩).symm)⟩
    rw [Keys.plain, plainOn, via_serve, via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨u, ?_, rfl⟩
    convert mem using 3
    funext x s
    cases x <;> rfl
  obtain ⟨a, b⟩ := staged p F C' K X τ run ⟨lead⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => one (a D), fun W D h => one (b W D h)⟩

open FirstKeys in
theorem eachFirstKeyed : EachFirstKeyed := by
  intro p F panel C' K X L c write wrap lead back z N d a₀ τ run ε χ g msg T H key fit tg hR hχ hT two ⟨gk, ho⟩
  have hT := hT T rfl
  have one {B : Type} {RB : B → Type} {chance} {pre : Prog B RB Unit} (ground : Grounded K X chance pre run) :
      0 < chance (firstKeyedAt panel H key d.draw N msg T L (FirstKeys.coordinator panel c K X write wrap lead back χ a₀ pre run g msg)) := by
    obtain ⟨h, val, Z, all⟩ := First.ready (H := H) (msg := msg) chooses parts point fit tg hχ ground g gk ho
    obtain ⟨r, hr, e, x, V, hd, e₁, e₂, rdy, pass, kp, dg, pl⟩ := all _ T _ _ _ _ _ _ _ FirstKeys.passing hT (over_keys (L := L) Z) {} rfl rfl
    obtain ⟨r', hr', ks, e₃, hk⟩ := derives (panel := panel) (ν := d.draw) (N := N) (H := H) (T := T) (key := key) Z two kp x
    obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (FirstKeys.step panel L d.draw N H T Z.host key)
      (((First.after panel c key.pub msg (leadOf a₀ e)).via (First.late _ _)).via (FirstKeys.lift K)) ({ r.2.1 with keys := ks }, Z.at' x))
    obtain ⟨sg, out⟩ := FirstKeys.signsAt p F panel C' c K L B RB _ N _ T _ _ key χ msg ε hd { r.2.1 with keys := ks } _ V _ fit.joined.profile fit.joined.frame
      tg.2.1 hR hχ hT fit.room.2.1 fit.room.2.2 gk.1 gk.2.1 gk.2.2 rdy ⟨hk, dg, 0, pl trivial⟩ u hu
    have mem : u ∈ (lawWith (FirstKeys.step panel L d.draw N H T Z.host key)
        (FirstKeys.coordinator panel c K X write wrap lead back χ a₀ pre run g msg) ({}, Z.first)).support := by
      refine mem_lawWith_seq.2 ⟨r, by rw [lawWith_via]; exact hr, ?_⟩
      rw [e₁, show r.2 = (r.2.1, Z.at' x) from Prod.ext rfl e₂]
      exact mem_lawWith_seq.2 ⟨r', hr', e₃ ▸ hu⟩
    refine Z.pos _ ⟨u.2.2, ?_⟩
    rw [firstKeyedAt, FirstKeys.plain_bind, mem_lawWith_seq]
    refine ⟨((u.1, u.2.1), u.2.2), ?_, mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨_, out pass, pass.2.2.2, sg⟩).symm)⟩
    rw [FirstKeys.plain, First.plain, via_serve, via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨u, ?_, rfl⟩
    convert mem using 3
    funext x s
    cases x <;> rfl
  obtain ⟨a, b⟩ := staged p F C' K X τ run ⟨lead⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => one (a D), fun W D h => one (b W D h)⟩

end MoulinCores.Run.Signs
