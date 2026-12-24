import LargeTables.Witness.Honest.RealStart
import LargeTables.Witness.Honest.Steps
import LargeTables.Proof.Join.Rules
import MoulinCores.Witness.Oracle
import MoulinCores.Witness.Wire.Run.Tally

/-! # The real engine at one point -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
variable {p : Profile} {F : Frame p}

theorem via_every {H Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} [Fintype H] [Inhabited β] (k : (x : Q) → Prog Q' R' (R x)) (f : H → Prog Q R β) :
    (every f).via k = every fun j => (f j).via k := by
  unfold every
  generalize (default : H → β) = y
  induction (univ : Finset H).toList generalizing y with
  | nil => rfl
  | cons j l ih => simp only [List.foldlM_cons, via_bind, via_map, ih]
theorem every_eq {G : Setting} {β : Type} [Inhabited β] (f : G.H → Prog G.Call (Call.Ans G) β) : every f = all f := by
  unfold every all; congr; funext y j; congr; exact Subsingleton.elim ..
/-- The public reply, as the coordinator forms it. -/
def pubOf (P : F.setting.Program) (e : p.Party → F.setting.Reply) : Option F.setting.Pub := ((univ : Finset p.Party).toList.head?.map e).bind fun
  | .notes x => some (.notes x) | .level x => some (.level x) | .blind x => some (.blind x)
  | .form _ y o => some (.opened (fun l ρ => if ρ ∈ P.rings then listAt ρ F.setting.f' y ((F.kind ρ).pts.x l) else 0) o) | _ => none
theorem via_rounds (P B c n i m g) : (mailRounds (F := F) P B c n i m g).via F.mailPorts.pass = callRounds P B c n (pubOf P) i m g := by
  induction i generalizing m g with
  | zero => rfl
  | succ i ih =>
    have a (z : Option F.setting.Pub) : (z.elim (pure g) fun x => (fun a : F.Dg × F.setting.Coins => (a.1, g.2 + 1)) <$>
        call (R := fun z : F.Mail => Call.Ans _ z.call) (Mail.hash (.chain g.2 g.1 x))).via F.mailPorts.pass =
        z.elim (pure g) fun x => (fun a : F.Dg × F.setting.Coins => (a.1, g.2 + 1)) <$> call (R := Call.Ans F.setting) (Call.hash (.chain g.2 g.1 x)) := by
      cases z with
      | none => rfl
      | some x => exact (via_map ..).trans (congrArg _ (via_call ..))
    have b : (every fun j => call (R := fun z : F.Mail => Call.Ans _ z.call) (Mail.reply j n (P.answer B c m j))).via F.mailPorts.pass =
        all fun j => call (R := Call.Ans F.setting) (Call.reply j n (P.answer B c m j)) :=
      by
      refine (via_every (β := F.setting.Sent) _ _).trans ((every_eq (G := F.setting) (β := F.setting.Sent) _).trans ?_)
      exact congrArg (all (G := F.setting) (β := F.setting.Sent)) (funext fun j => via_call (R := fun z : F.Mail => Call.Ans _ z.call) _ (Mail.reply j n _))
    simp only [mailRounds, callRounds, via_bind, ih]
    exact congrArg₂ _ (a _) (funext fun _ => congrArg (· >>= _) b)
theorem exists_head [Nonempty p.Party] : ∃ j, (univ : Finset p.Party).toList.head? = some j := by
  rcases e : (univ : Finset p.Party).toList with _ | ⟨j, l⟩
  exacts [absurd (toList_eq_nil.1 e) univ_nonempty.ne_empty, ⟨j, rfl⟩]
theorem pubOf_blind [Nonempty p.Party] (P : F.setting.Program) (e) : ∃ j, (∃ y, pubOf P e = some (.blind y)) ↔ ∃ y, e j = .blind y := by
  obtain ⟨j, hj⟩ := exists_head (p := p)
  refine ⟨j, ?_⟩
  cases h : e j <;> simp [pubOf, hj, h]
/-- From a fixed function for the hash of the engine to the random oracle. -/
theorem pos_of_point {G : Setting} {C C' : Finset G.H} {X : G.Profile} {f} {m : Prog G.Call (Call.Ans G) Prop} {t u}
    (h : (True, u) ∈ (lawWith (under (pointed f) (engine C C' X)) m ({ parties := { hid := t } }, ())).support) : 0 < (real C C' X).Pr m := by
  have full (z : G.Hash) : f z ∈ (Hash.law G z).support := by cases z <;> exact PMF.mem_support_uniformOfFintype _
  have two : (True, u.1) ∈ (lazy (Hash.law G) (m.serve (engine C C' X) { parties := { hid := t } }) fun _ => none).support := by
    refine MoulinCores.Witness.lazy_of_fixed _ full (fun _ _ e => by simp at e) ?_
    erw [fixed_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨_, h, rfl⟩
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨v, hv, ev⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  exact (PMF.mem_support_bind_iff ..).2 ⟨({ parties := { hid := t } }, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨v, hv, congrArg Prod.fst ev⟩⟩

set_option maxHeartbeats 800000 in
/-- The real engine at one point of its hash gives each batch any start. -/
theorem partReal : PartReal := by
  intro p F X C' fix S z mended
  have ok := S.frame.engine
  have prof := programsGood p F X C' S.frame S.rules
  haveI : Nonempty p.Party := Fintype.card_pos_iff.1 (by have := ok.holders; exact lt_of_lt_of_le (by omega) this)
  have big : 4 ≤ Fintype.card F.Dg := z.1 ▸ le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num))
  let d (k : Fin 4) : F.Dg := (Fintype.equivFin F.Dg).symm (k.castLE big)
  have inj : Injective d := fun a b e => Fin.castLE_injective big ((Fintype.equivFin F.Dg).symm.injective e)
  let rid : F.setting.Name → F.Dg := fun | .inl x => d (kindOf x.1) | .inr _ => d 0
  let fin (g : F.Dg) : F.Dg := if g = d 0 then d 1 else d 0
  obtain ⟨c, clear⟩ := exists_clear (G := F.setting) fun ρ => by
    have two : 16 ≤ 2 ^ 256 := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 4 ≤ 256 by norm_num))
    cases ρ
    exacts [z.2.2.2.1 ▸ two, z.2.2.2.2.1 ▸ two, z.2.2.2.2.2.1 ▸ two, z.2.2.2.2.2.2.1 ▸ (by norm_num [Common.q])]
  let hid (aid : Fin 4 → F.setting.Streams) : F.setting.Table := ⟨Function.extend d aid 0, 0, 0, 0, 0, 0⟩
  let h := hostOn (pointed (hashOf rid fin c)) C' X.profile
  refine ⟨{
    τ := F.setting.Real × Unit, Aid := F.setting.Streams, h, some := 0, first := fun aid => ({ parties := { hid := hid aid } }, ()), last := fun k => fin (d k)
    St := fun aid u n _ t mem => u.1.parties.hid = hid aid ∧ u.1.parties.known = some (fun _ => ⟨0, 0, 0, 0, 0, 0⟩) ∧ (∀ j, u.1.salts.count j = n) ∧
      u.1.store = t ∧ u.1.memory = mem
    init := fun aid => ?_, store := fun aid u n D t mem e y hs => ?_, batch := fun o P w D t mem hP _ _ hg hw => ?_ }, fun i hi => ?_, ⟨fun i hi => ?_, fun C aid =>
      ⟨under (pointed (hashOf rid fin c)) (engine C C' X.profile), fun a b => Twinned C (hid aid) a.1 b.1, ⟨⟨⟨rfl, rfl⟩, rfl, nofun, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
        fun z a b k r y hy => (pair_step (fun x e _ => k x e ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩) r y hy).imp id (And.imp_right fun ⟨_, x⟩ => ⟨_, x⟩), fun m u hu => pos_of_point hu⟩⟩,
    fun aid m u hu => pos_of_point hu⟩
  · refine ⟨((), { parties := Parties.fix { hid := hid aid } fun _ => ⟨0, 0, 0, 0, 0, 0⟩ }, ()), ?_, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    erw [via_call, lawWith_call]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  · refine ⟨((), { u.1 with store := u.1.store.put .short e y }, ()), ?_, hs.1, hs.2.1, hs.2.2.1, by rw [← hs.2.2.2.1], hs.2.2.2.2⟩
    erw [lawWith_call]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  · have req (σ) : X.profile (.inl (o, σ)) = some ⟨P, σ⟩ := by simp only [Rules.profile, hP, Option.map_some]
    obtain ⟨g, sh, -⟩ := prof _ _ (req (Classical.arbitrary _))
    obtain ⟨a, a0, ha⟩ := exists_streams (fix := fun g => fix o g) ok g sh S.sets.2 (d (kindOf o)) (map_zero _) hw
    refine ⟨a, fun aid u n ea ⟨s1, s2, s3, s4, s5⟩ => ?_⟩
    obtain ⟨r, hr⟩ := (lawWith h (plain F.mailPorts (mailClerk X C' fix) o (n + 1)) u).support_nonempty
    refine ⟨r, hr, ?_⟩
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [every_eq (G := F.setting)] at hx
    obtain ⟨⟨x1, x2, x3, -⟩, x5⟩ := draws_on (by rw [s2]; rfl) s3 x hx
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [every_eq (G := F.setting)] at hy
    have hg' : Given P x.2.1.store x.2.1.memory := by rwa [x2, x3, s4, s5]
    obtain ⟨⟨-, y1, y2, y3, y4, y5⟩, y6, y7⟩ := starts_on (B := C') (fix := fun g => fix o g) (priv := 0) (rid := d (kindOf o)) (req _) (u := x.2.2) rfl (fun j => by
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (x5 j).2.1
      exact ⟨by rw [← (x5 j).1, e]; rfl, (x5 j).2.2⟩) hg'.1 y hy
    obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨okF, hold⟩ := fixedOf_ok (C' := C') (priv := 0) (rid := d (kindOf o)) ok g (mended o P hP) S.sets.2 hg'
    obtain ⟨j₀, hj₀⟩ := exists_head (p := p)
    simp only [mailClerk, hP, Option.elim_some, via_rounds, y6, Option.map_some, Option.getD_some, hj₀, Option.bind_some] at hv
    obtain ⟨v1, sm, M, -, alg, made, v2⟩ := Fixed.rounds_point okF clear (pubOf_blind P) (P.depth + P.height + 4) (Setting.opening (d (kindOf o))) y.2 (d (kindOf o), 0)
      (by simp only [Setting.opening, Fixed.levels, fixedOf]; omega) hold y7 rfl (if_pos (Nat.zero_le _)).symm v hv
    obtain ⟨mt, zero⟩ := ha x.2.1 (x2.trans s4) (x3.trans s5) (funext fun k => by
      simp only [Parties.table, Table.mix, x1, s1, s2, Option.getD_some, hid, inj.extend_apply, ea]
      split_ifs with e
      exacts [rfl, (a0 k e).symm])
    have out (j) := Fixed.outs_zero okF alg made mt zero j
    refine ⟨fun j => ⟨(x5 j).2.1, by rw [y6]; rfl⟩, v1, ⟨by rw [sm.2.2.1, y1, x1, s1], by rw [sm.2.2.2, y2, x1, s2], fun j => by rw [sm.2.1, y5, (x5 j).2.2],
      by rw [sm.1, y3, x2, s4], funext fun j => by rw [(v2 j).2, out, y4, x3, s5]; rfl⟩, fun j => ?_⟩
    simp only [mailPorts, lawWith_call, h, hostOn, under, engine, lawWith_pure, PMF.pure_map, (v2 j).1, out]
    rfl
  · simp only [fin, inj.eq_iff, hi, if_true, if_false]; exact inj.ne (by decide)
  · simp only [fin, inj.eq_iff, show i ≠ 0 by rintro rfl; simp at hi, if_false]; simp [d]

end LargeTables.Witness.Honest
