import Refine.MoulinHelpedSealed.Proof.RepliesLateBase
/-! # The three replies past the commit point -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
variable {G : Setup} {V α : Type}
open Refine.Helped (Sound RoundOk Flies isTagged partyList)
open Refine.MoulinHelpedSealed.Ev (tookLate tookEarly sendP onEarly entered)
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {H : Here G} {key : KeyInfo} {v : Vals} {pl : Place G} {y inner : Bytes} {row : List Dig} {s}
/-- The claim on a reply at the place pl. -/
def RepliesAt (F : Fixed G V) (key : KeyInfo) (v : Vals) (a : Proc G) (H : Here G) (pl : Place G) (armed : List (Request (types G V))) (y inner : Bytes)
    (row : List Dig) : Prop := let c := unframe inner; let o := F.takes armed a (.reply y)
  match H.testAt F.X c.1 c.2 with
  | .error (_, w) => ∃ u, Drops a u o ∧ match w with
    | none => u = .nothing | some w => ∃ j ∈ a.t.parties, u = .complaint j ∧ w = le 1 (G.point j)
  | .ok x => F.Goes key v a H x c.1 (row.flatMap List.ofFn) o pl
/-- The tests, where a failed one leaves the memory m. -/
theorem Waiting.split {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k lock} (w : F.Waiting a H c k lock) (bk : H.ReadsBack F.X)
    (hp : F.Passes a y inner row) (armed) (m : Broadcast G → Memory G) (hm : ∀ r, (m r).batch.isSome ∧ ready (m r) = false)
    (bad : ∀ r u tags z, r.request.1 = [] → (Sessions.took c r u fun j e => F.tests a.th (faceOf a.memory 0) j e (tags j)) = some (.inl z) →
      F.stepped a r u tags = ((z, 0), m r))
    (good : ∀ x, H.l.cut (unframe inner).1 (unframe inner).2 = some x →
      (Sessions.took c (F.heardAt a H x (unframe inner).1) ((H.linkAt F.X x (unframe inner).1).received x) fun j e =>
        F.tests a.th (faceOf a.memory 0) j e (tagIn x j)) = some (.inr (k (F.heardAt a H x (unframe inner).1) (H.landingAt F.X x (unframe inner).1).lst)) →
      F.Goes key v a H x (unframe inner).1 (row.flatMap List.ofFn) (F.takes armed a (.reply y)) pl) : F.RepliesAt key v a H pl armed y inner row := by
  unfold RepliesAt
  dsimp only
  cases hx : H.l.cut (unframe inner).1 (unframe inner).2 with
  | none => rw [test_none hx]; exact ⟨_, w.uncut hp hx armed, rfl⟩
  | some x =>
    have T := w.took bk hx
    dsimp only at T
    generalize H.testAt F.X _ _ = o at T
    rcases o with ⟨_, u⟩ | x'
    · rcases T with ⟨rfl, e⟩ | ⟨j, hj, rfl, e⟩
      · exact ⟨_, (w.ends_with hp hx armed (bad _ _ _ _ rfl e) (hm _).1 (hm _).2).1 rfl, rfl⟩
      · exact ⟨_, (w.ends_with hp hx armed (bad _ _ _ _ rfl e) (hm _).1 (hm _).2).2 j rfl, j, hj, rfl, rfl⟩
    · obtain ⟨rfl, e⟩ := T
      exact good _ hx e
section
variable {c : Sessions.Phase G} {keep : OutputShares} {n : ℕ}
theorem Loading.ground (L : F.Loading a H c keep n) (h : F.Beside key v a H pl) (hF : F.Good) (sh : Shown F.X key s H pl) :
    F.Ground a H ∧ F.i ∈ a.t.holders := by
  have e : H.l.task.parties = a.t.holders := by rw [L.task.1]; exact (Refine.Helped.Prep.after_facts h.task).2.2.1
  have g := h.ground hF sh (e ▸ holders_sub)
  exact ⟨g, e ▸ g.mem⟩
/-- The memory after a reply to the load, whose run is then u. -/
def loaded (a : Proc G) (u : Sessions.Phase G) : Memory G := { a.memory with phases := update a.memory.phases 0 (some u) }
theorem Loading.quietly (L : F.Loading a H c keep n) (r : Broadcast G) : (loaded a (tookLate c r)).batch.isSome ∧ ready (loaded a (tookLate c r)) = false := by
  obtain ⟨b, hb, -⟩ := L.batch
  exact ⟨Option.isSome_iff_exists.2 ⟨b, hb⟩, by simp [ready, loaded, tookLate, L.open']⟩
theorem Loading.bad (L : F.Loading a H c keep n) (r u tags z) (hr : r.request.1 = [])
    (e : (Sessions.took c r u fun j e => F.tests a.th (faceOf a.memory 0) j e (tags j)) = some (.inl z)) : F.stepped a r u tags = ((z, 0), loaded a (tookLate c r)) := by
  obtain ⟨b, hb, -⟩ := L.batch
  rw [stepped_late hb L.load hr, e]; rfl
theorem Loading.good (L : F.Loading a H c keep n) {r u tags p} (hr : r.request.1 = [])
    (e : (Sessions.took c r u fun j e => F.tests a.th (faceOf a.memory 0) j e (tags j)) = some (.inr p)) : F.stepped a r u tags =
      let z := sendP (fun _ _ => 0) (tookLate c r) (Hop.eval F.X.ora (Sessions.asked p)); (z.1, loaded a z.2) := by
  obtain ⟨b, hb, -⟩ := L.batch
  rw [stepped_late hb L.load hr, e]; rfl
theorem later_none (L : F.Loading a H c keep n) (u k) : (loaded a u).phases (k + 1) = none :=
  (update_of_ne k.succ_ne_zero (some u) a.memory.phases).trans (L.phases k)
theorem loaded_at (a : Proc G) (u) : (loaded a u).phases 0 = some u := by simp only [loaded, update_self]
end
theorem replies_spread (hF : F.Good) {keep word told} (armed) (h : F.Beside key v a H (.spread keep word told)) (sh : Shown F.X key s H (.spread keep word told))
    (hy : y.length < 2 ^ 60) (hp : F.Passes a y inner row) : F.RepliesAt key v a H (.spread keep word told) armed y inner row := by
  obtain ⟨c, L, wt⟩ := h.placed
  obtain ⟨g, sg⟩ := L.ground h hF sh
  have w := L.waiting h g wt le_rfl
  refine w.split sh.back hp armed _ L.quietly L.bad fun x hx e => ?_
  have e := L.good rfl e
  unfold Goes
  dsimp only
  rw [afterLoad] at e
  cases hf : fit G.point H.l.task.parties H.l.task.f (H.landingAt F.X x (unframe inner).1).lst with
  | none => rw [hf] at e; exact (w.ends_with hp hx armed e (L.quietly _).1 (L.quietly _).2).1 rfl
  | some u =>
    rw [hf] at e
    dsimp only
    obtain ⟨t₁, t₂, t₃, t₄, -, -, -, t₅, -⟩ := shut_later (F := F) (x := x) w.n0 (unframe inner).1 (row.flatMap List.ofFn)
    have bg := w.begun' (x := x) hF hp hy
    generalize shutAfter F.X H [] x (unframe inner).1 (row.flatMap List.ofFn) = H' at t₁ t₂ t₃ t₄ t₅ bg ⊢
    rw [h.party]
    let r := F.heardAt a H x (unframe inner).1
    let m := listedSent H.l.task F.i u
    let c₂ : Sessions.Phase G := { tookLate c r with wait := some fun r l => ends (afterListed H.l.task key keep word told r l), log := (m, m.body keep) :: c.log }
    have g₂ : F.Ground (F.moved a inner row r (loaded a c₂)) (sentL H' keep m) :=
      g.later' h.task sg (t₁.trans L.task.1) (t₂.trans h.party) t₅ (t₄.trans g.zero)
    obtain ⟨S, K, T, et⟩ := Refine.Helped.Prep.IsBatch.after (key := key) h.task g.whole
    have et' : H.l.task = .batch S key ⟨K, 0, 0, T⟩ := L.task.1.trans et
    have fl : (sentL H' keep m).l.fields = H.l.task.rounds.getD 18 [] :=
      (show _ = H'.l.task.rounds.getD H'.l.n [] from if_pos g₂.zero).trans (by rw [t₁, t₃, L.count.1])
    have shp : Linking.Shaped H.l.task F.i (fun _ => True) (H.l.task.rounds.getD 18 []) m ∧ Lists H.l.task F.i (H.l.task.rounds.getD 18 []) m := by
      have hi := g.mem
      simp only [m]; rw [et'] at hf hi ⊢
      exact (load_shapes hi).2 _ u hf
    have kn := g₂.knows rfl
    have sh₂ : Linking.Shaped (sentL H' keep m).l.task (sentL H' keep m).l.party (fun _ => True) (sentL H' keep m).l.fields m := by
      rw [fl, g₂.party, show (sentL H' keep m).l.task = H.l.task from t₁]; exact shp.1
    have ft : Fitted (sentL H' keep m) := fitted_of kn (g₂.party ▸ g₂.mem) sh₂
      (by rw [fl, g₂.party, show (sentL H' keep m).l.task = H.l.task from t₁]; exact shp.2) rfl rfl rfl
    have L₂ : F.Loading (F.moved a inner row r (loaded a c₂)) (sentL H' keep m) c₂ keep 18 := by
      have := bg r (loaded a c₂); have cn := L.count
      exact ⟨⟨this.rid, this.th, this.nonce, this.seeds⟩, L.batch, loaded_at a c₂, later_none L _, ⟨t₁.trans L.task.1, L.task.2⟩,
        ⟨t₃.trans (by rw [cn.1]), congrArg (· + 1) cn.2.1, by show a.past.length + 1 + 1 = 18 + if a.t.slots = 0 then 0 else 1; omega⟩,
        ⟨L.last.1, m, c.log, rfl, rfl, rfl, rfl, rfl, rfl, ft⟩, L.own,
        fun q u => by rcases List.mem_cons.1 u with rfl | u; exacts [rfl, L.quiet q u], L.open'⟩
    have B : F.Beside key v (F.moved a inner row r (loaded a c₂)) (sentL H' keep m) (.listed keep word told) :=
      h.moved rfl g₂.party t₅ ⟨c₂, L₂, by rw [show (sentL H' keep m).l.task = H.l.task from t₁]⟩
    exact ⟨_, w.load_sends hp hx armed (.inr rfl) e L₂ B g₂ rfl (canon_of (o := keep) kn sh₂ trivial), B⟩
theorem replies_listed (hF : F.Good) {keep word told} (armed) (h : F.Beside key v a H (.listed keep word told)) (sh : Shown F.X key s H (.listed keep word told))
    (hy : y.length < 2 ^ 60) (hp : F.Passes a y inner row) : F.RepliesAt key v a H (.listed keep word told) armed y inner row := by
  obtain ⟨c, L, wt⟩ := h.placed
  obtain ⟨g, sg⟩ := L.ground h hF sh
  have w := L.waiting h g wt (by omega)
  refine w.split sh.back hp armed _ L.quietly L.bad fun x hx e => ?_
  have e := L.good rfl e
  unfold Goes
  dsimp only
  rw [afterListed] at e
  cases hf : fit G.point H.l.task.parties H.l.task.f (H.landingAt F.X x (unframe inner).1).lst with
  | none => rw [hf] at e; exact (w.ends_with hp hx armed e (L.quietly _).1 (L.quietly _).2).1 rfl
  | some u =>
    rw [hf] at e
    dsimp only
    obtain ⟨t₁, t₂, -, -, -, -, -, t₅, -⟩ := shut_later (F := F) (x := x) w.n0 (unframe inner).1 (row.flatMap List.ofFn)
    have bg := w.begun' (x := x) hF hp hy
    generalize shutAfter F.X H [] x (unframe inner).1 (row.flatMap List.ofFn) = H' at t₁ t₂ t₅ bg ⊢
    generalize ep : poolAt H.l.task key word told (F.X.ora (.a key.rho)) u = pool
    let r := F.heardAt a H x (unframe inner).1
    let c₂ : Sessions.Phase G := { tookLate c r with result := some (some pool) }
    have e' : F.stepped a r ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x) = ((.quiet, 0), loaded a c₂) := by subst ep; exact e
    have o := w.reply_eq hp hx armed
    dsimp only at o
    rw [e'] at o
    dsimp only at o
    rw [deposit_ready (c := c₂) (p := pool) (loaded_at a c₂) rfl] at o
    have bs : (loaded a c₂).batch.isSome := (L.quietly r).1
    have bg := bg r (loaded a c₂)
    have af := Refine.Helped.Prep.after_facts h.task
    have ta : H'.l.task = a.t.afterCommit := t₁.trans L.task.1
    have pa : H'.l.party = F.i := t₂.trans h.party
    have tp : H'.l.task.parties = a.t.holders := ta ▸ af.2.2.1
    have ts : H'.l.task.signers = a.t.signers := by rw [ta, Task.after_keepers]
    intro z hz
    have pad : F.padOn (F.point (.hash (.deposit a.rid (slotted pool.maskedKey)))) a.t.holders =
        H'.padsOnAt F.X H'.l.task.parties (Refine.Helped.Short.depositContext F.X H' pool) := by
      rw [padOn_eq (H := H') (t₁ ▸ g.new) pa sg (fun j m => g.home j (holders_sub m)) (fun j m ne => t₅ ▸ g.keys j (holders_sub m) ne), context_eq (rid := a.rid) bg.rid, tp]
    let term := depositShare c₂.transcript.task F.i pool (update c₂.own .pad (F.padOn (F.point (.hash (.deposit a.rid (slotted pool.maskedKey)))) a.t.holders))
    have ow : OffPad (update c₂.own .part term) (Refine.Helped.Short.afterDeposit F.X H' keep pool) := by
      refine OffPad.trans ?_ (after_part hz).symm
      have op : OffPad c₂.own keep := L.own
      rw [pa, ← pad, ← op.share, ta, ← L.task.2]
      exact op.update _ _
    have cn := L.count
    obtain ⟨e₁, e₂⟩ := deposit_code (N := F.N) (i := F.i) h.task g.whole (past := r :: a.past) (by have := cn.2.2; rw [List.length_cons]; omega)
      ({ (if F.i ∈ a.t.signers then {} else { sum := term } : Message G) with seeds := fun _ => none },
        fun k => ((if F.i ∈ a.t.signers then {} else { sum := term } : Message G).seeds k).map fun _ => (0 : Fin 64 → Dig) k, 0)
    have em : (F.moved a inner row r (loaded a c₂)).bytes F.i F.D (if F.i ∈ a.t.signers then {} else { sum := term }) 0 0 =
        if H'.l.party ∈ H'.l.task.signers then [] else H'.messageAt F.X { sum := Refine.Helped.Short.afterDeposit F.X H' keep pool .part } := by
      obtain ⟨pub, rd⟩ := hz.ready
      refine e₁.trans ?_
      rw [Refine.Helped.Short.term_message (Refine.Helped.Short.last_fields rd.toLoaded hz.last) (t₁ ▸ g.new), ← ow .part nofun, update_self, ← ta, pa, ts]
      by_cases m : F.i ∈ a.t.signers
      · exact (if_neg (by simp [m])).trans (if_pos m).symm
      · simp only [if_neg m]
    let c₃ : Sessions.Phase G := { c₂ with own := update c₂.own .part term }
    let b : Proc G := { F.moved a inner row r (loaded a c₂) with memory := loaded a c₃ }
    have dp : b.depth = a.depth + 1 := moved_depth (row := row) (inner := inner) w.d0 r (m := loaded a c₃) bs
    refine ⟨b, c₃, ?_, em ▸ e₂, rfl, dp, rfl, later_none L _, ow, fun z' hz' => ⟨hz', h.live, bs, loaded_at a c₃, fun b hb => ?_, h.ok,
      ⟨L.last.1, pa⟩, ⟨L.task.2, ta⟩, ⟨rfl, rfl⟩, fun q u => ?_, bg.rid, bg.th, h.quick, fun j m ne => t₅ ▸ h.keys j (holders_sub m) ne, t₅ ▸ h.mine⟩⟩
    · rw [o, ← em]
      simp only [b, c₃, moved, loaded, update_idem]
      rfl
    · obtain ⟨b', e, t⟩ := L.batch
      cases e.symm.trans hb; exact t
    · rcases List.mem_cons.1 u with rfl | u
      exacts [rfl, L.quiet q u]
/-- The word that holds the images, read after the commit point. -/
theorem images_eq {t : MoulinHelped.Task G} {l : List (Broadcast G)} (r : Broadcast G) (hl : 16 ≤ l.length) :
    (⟨t, r :: l⟩ : Transcript G).afterCommit.reply 4 = (⟨t, l⟩ : Transcript G).reply (if t.slots = 0 then 4 else 7) := by
  unfold Transcript.afterCommit
  split
  · simp only [Transcript.reply, List.reverse_cons]; rw [List.getD_append _ _ _ _ (by simp; omega)]
  · simp only [Transcript.reply, List.reverse_reverse, List.reverse_cons]
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega)]
    simp [show min 3 (l.length + 1) = 3 by omega]
theorem after_past {t : MoulinHelped.Task G} {l : List (Broadcast G)} (hl : l.length = lockAt t + 1) (q : ∀ r ∈ l, r.request.1 = []) :
    (⟨t, l⟩ : Transcript G).afterCommit.past.length = 17 ∧ ∀ r ∈ (⟨t, l⟩ : Transcript G).afterCommit.past, r.request.1 = [] := by
  unfold Transcript.afterCommit lockAt at *
  split <;> rename_i z
  · rw [if_pos z] at hl; exact ⟨hl, q⟩
  · rw [if_neg z] at hl
    refine ⟨by simp; omega, fun r m => ?_⟩
    simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | m
    · exact q r (List.mem_reverse.1 (List.mem_of_mem_take m))
    · rw [Transcript.reply, List.getD_eq_getElem _ _ (by simp; omega)]; exact q _ (List.mem_reverse.1 (List.getElem_mem _))
    · exact q r (List.mem_reverse.1 (List.mem_of_mem_drop m))
theorem passed_facts (H : Here G) (hb : Refine.Helped.Prep.IsBatch H.l.task key) (hn : H.l.n = lockAt H.l.task + 1) : let H₁ := passedAt H
    H₁.l.task = H.l.task.afterCommit ∧ H₁.l.n = 17 ∧ H₁.l.party = H.l.party ∧ H₁.l.attempts = H.l.attempts ∧ H₁.l.sid = H.l.sid ∧ H₁.l.digest = H.l.digest ∧
      H₁.l.nonce = H.l.nonce ∧ H₁.keys = H.keys ∧ H₁.seeds = H.seeds := by
  unfold passedAt lockAt at *
  split <;> rename_i z
  · rw [if_pos z] at hn; exact ⟨((Refine.Helped.Prep.after_facts hb).2.2.2.2 z).symm, hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem share_after {t : MoulinHelped.Task G} {l : Shares G} {i} (hb : Refine.Helped.Prep.IsBatch t key) (hi : i ∈ t.holders) :
    Sessions.share l t.afterCommit i = Sessions.share l t i := by
  have a := (Refine.Helped.Prep.after_facts hb).2.2.1
  have m : i ∈ t.afterCommit.parties := a ▸ hi
  have m' := holders_sub hi
  obtain ⟨S, ⟨K, _ | k, w, T⟩, rfl⟩ := hb
  · rfl
  · exact (if_pos m).trans (if_pos m').symm
theorem replies_locked (hF : F.Good) {κ} (armed) (h : F.Beside key v a H (.locked κ)) (sh : Shown F.X key s H (.locked κ))
    (hy : y.length < 2 ^ 60) (hp : F.Passes a y inner row) : F.RepliesAt key v a H (.locked κ) armed y inner row := by
  obtain ⟨b, k, E, wt, dn, out⟩ := h.placed
  obtain ⟨hn, -, -, sg, -⟩ := sh.count
  rw [h.party, E.task] at sg
  have g := h.ground hF sh (E.task ▸ Subset.rfl)
  have lk : 16 ≤ lockAt H.l.task ∧ lockAt H.l.task ≤ 17 := by unfold lockAt; split <;> omega
  have w := E.waiting h g wt (by omega)
  refine w.split sh.back hp armed (fun _ => { a.memory with batch := some { b with wait := none } }) (fun _ => ⟨rfl, w.unready⟩)
    (fun r u tags z hr e => by rw [stepped_locked E.batch (E.phases 0) hr, e]) fun x hx e => ?_
  have e := (stepped_locked E.batch (E.phases 0) (r := F.heardAt a H x (unframe inner).1) rfl ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x)).trans
    (by rw [e, dn])
  unfold Goes
  dsimp only
  obtain ⟨t₁, t₂, t₃, t₄, -, -, -, t₅, -⟩ := shut_later (F := F) (x := x) w.n0 (unframe inner).1 (row.flatMap List.ofFn)
  have bg := w.begun' (x := x) hF hp hy
  obtain ⟨S₀, K₀, e₀⟩ := h.task
  have al := alike_after E g.whole (E.task ▸ g.new) (E.task ▸ g.many) h.party g.hi (by
    have := g.hi; simp only [In, Setup.members, mem_filter, mem_univ, true_and] at this
    rw [this, e₀]; exact h.home) (x := x) (unframe inner).1 (row.flatMap List.ofFn) (r := F.heardAt a H x (unframe inner).1) fun d => by have := E.depth; omega
  generalize shutAfter F.X H [] x (unframe inner).1 (row.flatMap List.ofFn) = H' at t₁ t₂ t₃ t₄ t₅ bg al ⊢
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ := passed_facts (key := key) H' (t₁ ▸ sh.batch) (by rw [t₃, t₁, hn])
  rw [t₁, E.task] at p₁
  generalize passedAt H' = H₁ at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ ⊢
  let r := F.heardAt a H x (unframe inner).1
  let b' := tookEarly F.i (F.runs (a.coins F.i r.sid)) b r ((H.linkAt F.X x (unframe inner).1).received x)
  have tr : b'.transcript = ⟨a.t, r :: (a.past ++ [({} : Broadcast G)])⟩ := by simp only [b', tookEarly, E.transcript]
  have ta : b'.transcript.afterCommit.task = a.t.afterCommit := by rw [Transcript.after_t, tr]
  obtain ⟨S, K, T, et⟩ := Refine.Helped.Prep.IsBatch.after (key := key) h.task g.whole
  have cnt := E.count
  have im : (b'.transcript.afterCommit.reply 4).word = H.images := by
    rw [tr, images_eq r (by simp; omega), Refine.Helped.Here.images, E.replies _ (by split <;> omega), E.transcript, E.task]
  let keep := keepOf H' κ v
  have op : OffPad (entered F.i F.store.1 b' κ).own keep := entered_keep (t₂.trans h.party) out al (by rw [ta, share_after h.task sg, h.share]; rfl)
  let m : Outgoing G OutputShares := loadSent H₁.l.task
  let c₂ : Sessions.Phase G := { entered F.i F.store.1 b' κ with
    wait := some fun r l => ends (afterLoad H₁.l.task F.i key keep H.images κ.revealed r l), log := [(m, m.body keep)] }
  let M : Memory G := ⟨some b', update a.memory.phases 0 (some c₂)⟩
  have e' : ∃ τ, F.stepped a r ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x) = ((.sent (sentL H₁ keep m).l.last, τ), M) := by
    refine ⟨Ev.tagsOf (fun _ _ => 0) (entered F.i F.store.1 b' κ) (.send m fun _ _ => .fail), e.trans ((Ev.commit_batch (ta.trans et)).trans ?_)⟩
    rw [Ev.loading, load_start _ _ _ keep, im, ta, ← p₁]
    show ((Response.sent (m.body (entered F.i F.store.1 b' κ).own), _), (⟨some b', update a.memory.phases 0 (some { entered F.i F.store.1 b' κ with
      wait := some _, log := [(m, m.body (entered F.i F.store.1 b' κ).own)] })⟩ : Memory G)) = _
    rw [show m.body (entered F.i F.store.1 b' κ).own = m.body keep from op.load _]
    rfl
  obtain ⟨τ, e'⟩ := e'
  have pa : (sentL H₁ keep m).l.party = F.i := p₃.trans (t₂.trans h.party)
  have ks : (sentL H₁ keep m).keys = H.keys := p₈.trans t₅
  have g₂ : F.Ground (F.moved a inner row r M) (sentL H₁ keep m) := g.later' h.task sg p₁ pa ks (p₄.trans (t₄.trans g.zero))
  have fl : (sentL H₁ keep m).l.fields = H₁.l.task.rounds.getD 17 [] := (show _ = H₁.l.task.rounds.getD H₁.l.n [] from if_pos g₂.zero).trans (by rw [p₂])
  have shp : Linking.Shaped H₁.l.task F.i (fun _ => True) (H₁.l.task.rounds.getD 17 []) m ∧ Lists H₁.l.task F.i (H₁.l.task.rounds.getD 17 []) m := by
    have hi : F.i ∈ H₁.l.task.parties := g₂.mem
    simp only [m]; rw [p₁, et] at hi ⊢
    exact (load_shapes hi).1
  have kn := g₂.knows rfl
  have sh₂ : Linking.Shaped (sentL H₁ keep m).l.task (sentL H₁ keep m).l.party (fun _ => True) (sentL H₁ keep m).l.fields m := by rw [fl, pa]; exact shp.1
  have ft : Fitted (sentL H₁ keep m) := fitted_of kn (g₂.party ▸ g₂.mem) sh₂ (by rw [fl, pa]; exact shp.2) rfl rfl rfl
  have ap := after_past (t := a.t) (l := r :: (a.past ++ [({} : Broadcast G)])) (by rw [← E.task]; simp; omega) fun q u => by
    rcases List.mem_cons.1 u with rfl | u; exacts [rfl, quiet_snoc h.requests q u]
  rw [← tr] at ap
  have L₂ : F.Loading (F.moved a inner row r M) (sentL H₁ keep m) c₂ keep 17 := by
    have := bg r M
    refine ⟨⟨p₅.trans this.rid, p₆.trans this.th, p₇.trans this.nonce, p₉.trans this.seeds⟩, ⟨b', rfl, congrArg (·.task) tr⟩, by simp only [moved, M, update_self],
      fun k => (update_of_ne k.succ_ne_zero (some c₂) a.memory.phases).trans (E.phases _), ⟨p₁, ta⟩, ⟨p₂, ap.1, ?_⟩, ⟨rfl, m, [], rfl, rfl, rfl, rfl, rfl, rfl, ft⟩, op, ap.2, rfl⟩
    show a.past.length + 1 + 1 = 17 + if a.t.slots = 0 then 0 else 1
    rw [E.task, lockAt] at hn
    by_cases z : a.t.slots = 0
    · rw [if_pos z] at hn ⊢; omega
    · rw [if_neg z] at hn ⊢; omega
  have B : F.Beside key v (F.moved a inner row r M) (sentL H₁ keep m) (.spread keep H.images κ.revealed) := h.moved rfl pa ks ⟨c₂, L₂, rfl⟩
  exact ⟨_, w.load_sends hp hx armed (.inl rfl) e' L₂ B g₂ rfl (canon_of (o := keep) kn sh₂ trivial), B⟩
end Fixed
end Refine.MoulinHelpedSealed
