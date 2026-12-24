import SeedEngine.Proof.Game.MidPlain
import SeedEngine.Proof.Game.MidFollowLaw
/-! The main view, the doom and the spoil. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem replies_round_zero {P : G.Program} (u : G.Seen) {p : G.Place} (hp : P.round p = 0) : P.replies u p = 0 := by
  have := when_prog_le P p
  unfold Program.replies Program.reply
  rw [show P.when (.prog p) = 0 by omega]
  rfl

theorem opens_of_recorded {P : G.Program} {p : G.Place} (hr : P.Recorded (.prog p)) (nl : ¬ P.Loose p) (nm : ¬ P.Matched p) :
    P.Opens p .fixed ∨ P.Opens p .bare := by
  obtain ⟨a, b, c, d⟩ := hr
  unfold Program.Matched at nm
  cases e : P.role p with
  | idle => simp only [Program.when, e, ne_eq, not_true] at a
  | input j f => exact absurd ⟨p, rfl, .inr ⟨j, f, e, by simpa only [e, not_not] using nm⟩⟩ c
  | note j f => exact absurd ⟨p, rfl, .inl ⟨j, f, e⟩⟩ c
  | kept S φ => simp only [e, not_true] at nm
  | loose S φ w => exact absurd ⟨S, φ, w, e⟩ nl
  | sum S t w k x => exact absurd ⟨p, S, t, w, k, x, rfl, e⟩ b
  | opened S φ how =>
    cases how
    · exact .inl ⟨S, φ, e⟩
    · simp only [e, not_true] at nm
    · exact .inr ⟨S, φ, e⟩

namespace Taking
variable {v mv : G.View} {y : G.Entry} {d : Prop} {rc lg} {e : G.Replies} {k : ℕ} (c : Taking X M m Γ i n h B T v)
include c

/-- A stream with the same rest that meets the record at matched places meets it at all places but loose ones. -/
theorem meets_record (hX : X.Ok M) {Γ' : Ghost G} (f : Followed m Γ Γ' i n h.rid B T v mv d rc lg e k)
    (ns : T.spoil = none) (hS : ¬ B.req.prog.Sealed) (x : G.Priv) {a : G.Stream}
    (hr : (M B.req.prog).rest (pick a (m.2.1.F.streams B.req.prog h.rid)) = (M B.req.prog).rest (m.2.1.F.streams B.req.prog h.rid))
    (q : ∀ p b, B.req.prog.Matched p → rc (.prog p) = some b → ¬ B.req.prog.Loose p →
      B.req.prog.truth (handAt m.2.1 h.rid B a) (B.privs x) (B.req.prog.replies mv.seen) p = b) (r : ℕ) :
    ∀ p b, B.req.prog.round p = r → rc (.prog p) = some b → ¬ B.req.prog.Loose p →
      B.req.prog.truth (handAt m.2.1 h.rid B a) (B.privs x) (B.req.prog.replies mv.seen) p = b := by
  have good := c.hs.good hX c.hB
  have al : (M B.req.prog).Alike (m.2.1.world h.rid B).toHand (handAt m.2.1 h.rid B a) := ⟨(known_pick a _).symm, hr.symm, rfl, rfl⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro p b hp hb nl
    by_cases mt : B.req.prog.Matched p
    · exact q p b mt hb nl
    rw [(f.truths ns hS p b x hb nl).2]
    rcases opens_of_recorded (f.recorded _ b hb).1 nl mt with z | z
    · exact ((good.unread.1 _ _ c.name.values al).1 _ _ _ _ p z).symm
    · have pos : 1 ≤ B.req.prog.round p := by
        have := when_prog_le B.req.prog p
        have := (f.recorded _ b hb).1.1
        omega
      have run : ∀ W : G.Hand, (∀ p', B.req.prog.Formed p' → B.req.prog.round p' < B.req.prog.round p →
          B.req.prog.truth W (B.privs x) (B.req.prog.replies mv.seen) p' = B.req.prog.replies mv.seen p') →
          B.req.prog.truth W (B.privs x) (B.req.prog.run W (B.privs x) (B.req.prog.replies mv.seen) (B.req.prog.round p - 1)) p =
            B.req.prog.truth W (B.privs x) (B.req.prog.replies mv.seen) p := fun W hW => by
        rw [Runs.unique (e := B.req.prog.replies mv.seen) (fun p' z => replies_round_zero _ z) fun p' _ le => by
          split_ifs with g
          exacts [(hW p' g (by omega)).symm, rfl]]
        exact truth_before (before_before (by omega) _) _ _
      rw [← run _ fun p' g lt => ih _ (hp ▸ lt) p' _ rfl (f.settled ns hS p b p' hb nl g lt) (not_loose_of_formed g),
        ← run _ fun p' g lt => (f.truths ns hS p' _ x (f.settled ns hS p b p' hb nl g lt) (not_loose_of_formed g)).2.symm]
      exact (((good.cancels _ _ (B.privs x) (B.req.prog.replies mv.seen) (B.req.prog.round p - 1) c.name.values al rfl
        fun p' z _ => absurd (good.unread.2 p' z) hS).1 p (by omega)).1 z).symm

theorem pick_table (a : G.Stream) :
    pick a ((m.1.table B.req.prog).src h.rid) = pick a (m.2.1.F.streams B.req.prog h.rid) := funext fun U => by
  unfold pick
  split_ifs with q
  exacts [rfl, (c.hs.base.table_streams c.run.honest.2.1 h.rid q).1]

/-- The test that the simulator hands to the helper at a spoil is the one that the log gives. -/
theorem fair_world (hX : X.Ok M) {Γ' : Ghost G} (f : Followed m Γ Γ' i n h.rid B T v mv d rc lg e k)
    (ns : T.spoil = none) (hS : ¬ B.req.prog.Sealed) (one : ∃ j x, B.priv j = some x) :
    Fair M (m.2.1.shift h.rid (renamed B e k True) lg (m.2.1.opened h.rid)) (.inr (.world h.rid fun a =>
      (M B.req.prog).rest (pick a ((m.1.table B.req.prog).src h.rid)) = (M B.req.prog).rest (m.2.1.F.streams B.req.prog h.rid) ∧
      ∀ p b, rc (.prog p) = some b → ¬ B.req.prog.Loose p → B.req.prog.truth
        ⟨pick a ((m.1.table B.req.prog).src h.rid), fun s c => (B.req.prog.reads s c).map fun _ => B.car s c, B.car, 0⟩
        (fun j => (B.priv j).getD one.choose_spec.choose) (B.req.prog.replies mv.seen) p = b)) := by
  have w := c.name
  have good := c.hs.good hX c.hB
  have sp := w.spoil
  rw [ns] at sp
  have lg0 : (m.2.1.shift h.rid (renamed B e k True) lg (m.2.1.opened h.rid)).log h.rid = lg := by simp [Vault.shift]
  refine ⟨renamed B e k True, one, shift_records, trivial, by simpa [Vault.shift] using sp.2.1, fun a => ?_⟩
  have pin : (m.2.1.shift h.rid (renamed B e k True) lg (m.2.1.opened h.rid)).pin h.rid =
    some ((M B.req.prog).rest (m.2.1.F.streams B.req.prog h.rid)) := w.pin
  rw [lg0, pin, Option.some.injEq]
  beta_reduce
  rw [c.pick_table]
  have las : ∀ p, ¬ B.req.prog.Loose p → ∀ e', B.req.prog.truth
      ⟨pick a (m.2.1.F.streams B.req.prog h.rid), fun s c => (B.req.prog.reads s c).map fun _ => B.car s c, B.car, 0⟩
      (fun j => (B.priv j).getD one.choose_spec.choose) e' p =
      B.req.prog.truth (handAt m.2.1 h.rid B a) (privs B one) e' p := fun p nl e' =>
    truth_las good.shape hS (handAt m.2.1 h.rid B a) (privs B one) e' nl 0
  refine and_congr_right fun hr => ⟨fun q p l hl nl => ?_, fun q p b hb nl => ?_⟩
  · obtain ⟨a1, a2⟩ := f.logged _ l hl
    obtain ⟨b, a2⟩ := Option.isSome_iff_exists.1 a2
    obtain ⟨u, z, a3, a4⟩ := f.matched ns p b a1 a2
    obtain rfl := Option.some.inj (hl.symm.trans a3)
    exact (truth_before (a4 (.inr hS)) _ _).trans ((las p nl _).symm.trans (q p b a2 nl))
  · rw [las p nl]
    refine c.meets_record hX f ns hS _ hr (fun p b mt hb nl => ?_) _ p b rfl hb nl
    obtain ⟨u, z, a3, a4⟩ := f.matched ns p b mt hb
    exact (truth_before (a4 (.inr hS)) _ _).symm.trans (q p _ a3 nl)

/-- The spoil, if the step has brought the doom to a program that is not sealed. -/
theorem spoils_law (hX : X.Ok M) (f : Followed m Γ (Γ.set i n (h.took v y)) i n h.rid B T v mv d rc lg e k) {cp : G.Copy} :
    ∀ r ∈ (lawWith (inner X M true)
      (spoils₀ (M B.req.prog) B.req.prog (m.1.table B.req.prog) h.rid (retracked T mv d k e rc T.spoil))
      (m.2.1.shift h.rid (renamed B e k B.spoiled) lg (m.2.1.opened h.rid), m.2.2)).support,
      ∃ sp sw op, r = (retracked T mv d k e rc sw, m.2.1.shift h.rid (renamed B e k sp) lg op, m.2.2) ∧
        (sw = none → T.spoil = none) ∧ ∀ T₀, NameOk X M (pending m.1 i n cp T₀, m.2.1.shift h.rid (renamed B e k sp) lg op, m.2.2)
          (Γ.set i n (h.took v y)) h.rid (renamed B e k sp) (retracked T mv d k e rc sw) := by
  intro r hr
  have w := c.name
  have sp := w.spoil
  unfold spoils₀ at hr
  by_cases q : d ∧ ¬ B.req.prog.Sealed ∧ T.spoil = none
  · obtain ⟨hd, hS, ns⟩ := q
    rw [if_pos ⟨hd, hS, ns⟩, seq_spoil, spoilF_eq (B := renamed B e k B.spoiled) shift_records hS c.joined c.not_first] at hr
    dsimp only at hr
    rw [dif_pos w.one, shift_note, lawWith_map] at hr
    erw [run_world (c.fair_world hX f ns hS w.one)] at hr
    rw [PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    have ha' := Pingo.Engine.Proof.on_passes ⟨m.2.1.F.hid h.rid, by
      simp only [worlds, if_true]
      intro B' _
      have : pick (m.2.1.F.hid h.rid) (m.2.1.F.streams B'.req.prog h.rid) = m.2.1.F.streams B'.req.prog h.rid := funext fun U => by
        unfold Func.streams pick; split_ifs <;> rfl
      exact ⟨congrArg _ this, fun p _ _ => congrFun (congrArg _ this) p⟩⟩ ha
    simp only [worlds, if_true] at ha'
    refine ⟨True, _, some a, Prod.ext rfl (Prod.ext (shift_open _) rfl), fun z => (nomatch z), fun T₀ => ?_⟩
    refine w.followed c.hh c.hp c.t c.sent c.not_first f (fun z => (nomatch z))
      ⟨trivial, hd, hS, c.joined, ⟨_, rfl⟩, a, rfl, ?_, ha' (renamed B e k True) shift_records⟩
    dsimp only
    rw [c.pick_table]; rfl
  · rw [if_neg q, lawWith_pure, PMF.mem_support_pure_iff] at hr
    refine ⟨_, _, _, hr, id, fun T₀ => w.followed c.hh c.hp c.t c.sent c.not_first f id ?_⟩
    revert sp q
    cases T.spoil with
    | none => exact fun sp q => ⟨sp.1, sp.2.1, fun hd => by_contra fun hS => q ⟨hd, hS, rfl⟩⟩
    | some W =>
      rintro ⟨a1, a2, a3, a4, a5, a, a6, a7, a8⟩ -
      simp only [worlds, if_true] at a8
      exact ⟨a1, f.stays a2, a3, a4, a5, a, a6, a7, a8 B c.hB⟩
end Taking

theorem shift_frame {V : Vault G} {rid : G.Dg} (hB : V.F.records rid = some B) (e k sp lg op) (rid' : G.Dg) :
    ((V.shift rid (renamed B e k sp) lg op).F.records rid').map (·.terms) = (V.F.records rid').map (·.terms) ∧
    ((V.shift rid (renamed B e k sp) lg op).F.records rid').map (·.req) = (V.F.records rid').map (·.req) := by
  by_cases q : rid' = rid
  · subst q; rw [shift_records, hB]; exact ⟨rfl, rfl⟩
  · rw [show (V.shift rid (renamed B e k sp) lg op).F.records rid' = V.F.records rid' from update_of_ne q ..]; exact ⟨rfl, rfl⟩

/-- A live run has taken the view `v`. After the simulator has followed it, the run is pending. -/
theorem inv_follow (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h)
    (hl : m.1.runs i n = .live (copy h.L)) (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last) {v : G.View} {y : G.Entry}
    (hy : m.2.1.F.entry i n = some fun _ => y) (leads : Leads X m.2.2.tab h.P h.rid v) (rid : v.rid = h.rid)
    (len : v.len = h.v.len + 1) (pre : v.upto h.v.len = h.v)
    (own : ∀ z, h.P.when z = v.len → h.P.owner z = some i → h.P.reply v.seen z = h.L.sent z)
    (test : v.len ≤ h.P.depth → h.P.test v.len (h.P.pub (h.P.replies v.seen)))
    (clear : i ∈ h.P.preparers → Clear h.P v.seen) :
    ∀ r ∈ (lawWith (inner X M true) (if i ∈ h.P.preparers then follows₀ h.P v T >>= spoils₀ (M h.P) h.P (m.1.table h.P) v.rid
        else pure T) m.2).support,
      r.2.2 = m.2.2 ∧ r.1.macs = T.macs ∧ r.2.1.F.hid = m.2.1.F.hid ∧ r.2.1.side = m.2.1.side ∧
      (r.2.1.F.store = m.2.1.F.store ∧ r.2.1.F.stood = m.2.1.F.stood) ∧ r.2.1.F.count = m.2.1.F.count ∧ r.2.1.F.salt = m.2.1.F.salt ∧
      r.2.1.F.stand = m.2.1.F.stand ∧ r.2.1.F.went = m.2.1.F.went ∧
      (∀ rid', (r.2.1.F.records rid').map (·.terms) = (m.2.1.F.records rid').map (·.terms) ∧
        (r.2.1.F.records rid').map (·.req) = (m.2.1.F.records rid').map (·.req)) ∧
      Inv X M (pending m.1 i n (copy (h.took v y).L) r.1, r.2) (Γ.set i n (h.took v y)) (some (i, n)) := by
  intro r hr
  obtain ⟨B, T', hB, hT', w⟩ := hs.run i n h hh
  obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
  have t : Took h v := ⟨rid, len, pre⟩
  have eP : h.P = B.req.prog := by unfold Past.P; rw [w.record.2.1]
  have prep : ∀ z, h.P.when z ≠ 0 → h.P.owner z = some i → i ∈ h.P.preparers := fun z a b =>
    owner_preparer (eP ▸ (hs.good hX hB).shape) a b
  by_cases hp : i ∈ h.P.preparers
  · have c : Taking X M m Γ i n h B T v := ⟨hs, hh, hl, hB, hT, hp, lt, t, leads⟩
    obtain ⟨mv, d, rc, lg, f, law⟩ := c.follows_law (y := y) ok hX
    rw [if_pos hp, lawWith_seq, eP, law, PMF.pure_bind, rid] at hr
    obtain ⟨sp, sw, op, rfl, hsw, name⟩ := c.spoils_law hX f (cp := copy (h.took v y).L) r hr
    exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, shift_frame hB _ _ _ _ _,
      hs.moved hh hl hB hT lt hy leads t own prep test clear f.hrc f.hlg hsw (fun _ => eP ▸ f.mine)
        (fun j n' h' _ a b q => f.others j n' h' a b q) (name _)⟩
  · rw [if_neg hp, lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    have st := w.state
    rw [hl] at st
    have s0 : h.sent ≠ 0 := by simpa using st.2.1
    have sent : h.sent = h.v.len + 1 := by simpa [s0] using w.count
    have := hs.moved (e := B.named) (k := B.stage) (sp := B.spoiled) (mv := T.main) (d := T.doomed) (k' := T.stage)
      (e' := T.named) (rc := T.record) (sw := T.spoil) (lg := m.2.1.log h.rid) (op := m.2.1.opened h.rid) hh hl hB hT lt hy
      leads t own prep test clear (fun _ _ a => a) (fun _ _ a => a) id (fun a => absurd a hp)
      (fun j n' h' _ a b q => (hs.runAt a (b ▸ hB) (b ▸ hT)).main q)
      ((hs.nameAt hB hT).still hh hl t sent (by simp [Vault.shift]) (by simp [Vault.shift]) (shift_records.trans hB.symm))
    rwa [show m.2.1.shift h.rid (renamed B B.named B.stage B.spoiled) (m.2.1.log h.rid) (m.2.1.opened h.rid) = m.2.1 from
      shift_self hB] at this

end SeedEngine.Proof.Game
