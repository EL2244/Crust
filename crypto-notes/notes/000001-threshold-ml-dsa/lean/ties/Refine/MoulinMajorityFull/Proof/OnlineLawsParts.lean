import Refine.MoulinMajorityFull.Proof.BatchSpread
import Refine.MoulinMajorityFull.Proof.KeyOpenRunLands
import Refine.MoulinMajorityFull.Proof.OnlineLawsAcc
import Refine.MoulinMajorityFull.Proof.OnlineLawsEcho
import Refine.MoulinMajorityFull.Proof.OnlineLawsGv
import Refine.MoulinMajorityFull.Proof.StartServe
open Common MoulinMajority
open moulin_majority_full.link.Link.Insts moulin_majority_full.rounds moulin_majority_full.wire
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

section
variable {Q : Type} {R : Q → Type} {α β : Type}
def oraAsked (ans : (q : Q) → R q) : Common.Prog Q R α → List Q
  | .ret _ => []
  | .draw p k => oraAsked ans (k p.support_nonempty.some)
  | .ask q k => q :: oraAsked ans (k (ans q))
omit X in
theorem oraAsked_bind (ans : (q : Q) → R q) (p : Common.Prog Q R α) (f : α → Common.Prog Q R β) :
    oraAsked ans (p >>= f) = oraAsked ans p ++ oraAsked ans (f (Tables.ev ans p)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact congrArg (z :: ·) (ih _)
omit X in
theorem oraAsked_map (ans : (q : Q) → R q) (p : Common.Prog Q R α) (f : α → β) :
    oraAsked ans (f <$> p) = oraAsked ans p := by
  rw [map_eq_pure_bind, oraAsked_bind]; exact List.append_nil _
omit X in
theorem oraAsked_each_mem (ans : (q : Q) → R q) : ∀ (n : ℕ) (f : Fin n → Common.Prog Q R α) (i : Fin n) {z : Q},
    z ∈ oraAsked ans (f i) → z ∈ oraAsked ans (each n f)
  | 0, _, i, _, _ => i.elim0
  | n + 1, f, i, z, h => by
    simp only [each, oraAsked_bind]
    cases i using Fin.cases with
    | zero => exact List.mem_append_left _ h
    | succ i =>
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      exact oraAsked_each_mem ans n (fun j => f j.succ) i h
end

omit X in
theorem pointsAsked_onOra {α : Type} (X : Tables) (p : Box.X α) (l : Line) :
    pointsAsked X (onOra p).run l = (oraAsked X.ora p).map Sum.inl := by
  show pointsAsked X (Except.ok <$> p.via fun z => call (Query.ora z)) l = _
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact congrArg (Sum.inl z :: ·) (ih _)
omit X in
theorem pointsAsked_lift_onOra {α : Type} (X : Tables) (p : Box.X α) (H : Here G) (l : Line) :
    pointsAsked X ((lift (onOra p) : Run G α).run H).run l = (oraAsked X.ora p).map Sum.inl := by
  have : ((lift (onOra p) : Run G α).run H) = onOra ((·, H) <$> p) := by
    simp only [lift, StateT.run_lift, onOra_map]; rfl
  rw [this, pointsAsked_onOra, oraAsked_map]

omit X in
theorem tab_halfRow_q {points : List field.Fq} {count : ℕ} {f : ℕ → Fq} (h : Audit.Tab Audit.IsQ points count f)
    (v : Vals) (hv : ∀ k < count, (v k).2 = f k) :
    Goods fqLaws points ∧ points.map fqLaws.val = halfRow halfQ v count := by
  refine ⟨fun y hy => ?_, List.ext_getElem (by simp [halfRow, h.1]) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (h.2 i hi).1
  · have hi : i < points.length := by simpa using h1
    simp only [List.getElem_map, halfRow, List.getElem_range, halfQ]
    rw [(h.2 i hi).2, hv i (h.1 ▸ hi)]

variable (gok : G.Ok) (d : Duty G) (keep : OutputShares) (H0 : Here G) (ts : List ℕ)

omit X in
theorem empty_from_spec (w : wire.Name) : empty w ⦃ v => ∃ c, v.val = [c] ∧ c.from = .Old ⦄ := by
  unfold empty
  refine spec_bind (field_of_spec _ _) fun f ⟨_, _, _, _, _, hfr, _⟩ => ?_
  refine spec_mono (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.new]; scalar_tac)) fun v hv => ⟨f, ?_, by rw [hfr]; rfl⟩
  rw [hv]; simp [alloc.vec.Vec.new]

include gok in
theorem party_w1 (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task) (hsmall : Small H0.l.task) (hstart : 2 ≤ H0.l.start)
    (hold : H0.l.party ∈ H0.l.task.parties) (htries : H0.l.attempts = ts.length) (hts : ts.length ≤ 255) (hne : ts ≠ []) (hmk : ¬ (H0.l.task matches .keygen _))
    (hk0 : H0.l.task.slots = 0)
    (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max) :
    ∀ (x : link.Link) (s : Here G) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)),
      PartyAt H0 ts 0 u0 x s → empty Name.Signing = Result.ok fs → dt.val = [alloc.vec.Vec.new U8] →
        LandsLate (partyRole X.K) keep (fun x => x.line) X.toTables
          (Moulin_majority_fullOpenOpener.prepRunningInst.carry x fs dt) { echo := H0.l.task.parties } s x.line
          fun _ x' _ _ s' => PartyAt H0 ts 1 u0 x' s' := by
  intro x s fs dt hx hfs hdt
  obtain ⟨⟨hL, hn, hb, hsl⟩, ht, hse, hst, htr, hnk, hat, -, hk, hr, hsd, -, -⟩ := hx
  obtain ⟨c, hc1, hc2⟩ := (spec_ok _).1 (hfs ▸ rounds_empty_spec (G := G) Name.Signing)
  obtain ⟨c', hc1', hc3⟩ := (spec_ok _).1 (hfs ▸ empty_from_spec Name.Signing)
  rw [hc1] at hc1'; cases hc1'
  have hdt' : dt = vecOne (alloc.vec.Vec.new U8) := by
    cases dt; simp only [vecOne, alloc.slice.Slice.into_vec]; congr 1; exact (Slice.eq_iff _ _).2 hdt
  subst hdt'
  have htr0 : s.l.attempts ≠ 0 := by rw [htr, htries]; exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hF : s.l.fields = [.echo "sign" s.l.task.partyList s.l.task.partyList] := by
    rw [Link.fields, if_neg htr0, show s.l.n - s.l.start = 0 by omega]; rfl
  have hseat : s.l.party ∈ s.l.task.partyList := (mem_olds (t := s.l.task)).2 (by rw [hse, ht]; exact hold)
  have hall := allParties_length_le gok (ht ▸ htOk)
  have holen : s.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
  have hkeys : ∀ j ∈ s.l.task.partyList, j ≠ s.l.party → (s.keys j).length = 64 := by
    rw [ht, hse, hk]; exact hkeys0
  have hflight : LinkRoundK .committed fs (vecOne (alloc.vec.Vec.new U8)) s
      (({ echo := H0.l.task.parties } : Outgoing G OutputShares).body keep) H0.l.task.parties false false .other := by
    refine ⟨echoRoundF gok (ht ▸ htOk) (ht ▸ hnp) (ht ▸ hsmall) (by rw [hat]; rfl) hn "sign" (by decide) s.l.task.partyList s.l.task.partyList []
      (by decide) hF hc1 (fun kept => by have := hc2 s.l.task s.l.n kept; rwa [targetParties_zero (ht ▸ hk0)] at this) (by decide) hseat (Finset.sort_nodup _ _) holen
      (fun j hj _ => by rw [← ht]; exact (mem_olds (t := s.l.task)).1 hj) (fun _ j hj hne' => hkeys j hj hne')
      (fun h => by simp at h) (fun _ => by funext k; simp only [cut]; split_ifs <;> rfl)
      (fun _ => by simp [MoulinMajority.pack, Rust.bytes, alloc.vec.Vec.new]), ?_⟩
    refine tradeFits_echoF "sign" s.l.task.partyList s.l.task.partyList [] hF hc1 (.inl ?_) (Finset.sort_nodup _ _) holen (by decide)
      (by decide) (by rw [hsd, ht, hse, hr]; exact hshows0) (((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2) (fun j hj hne' => hkeys j hj hne') hn
    exact hc3
  obtain ⟨⟨hFl, hFo, hfit, ht', hnp', hs'⟩, htf⟩ := hflight
  have hh := Link.send_kept_spec gok hL hn ht' hnp' hs' hFl hFo hfit htf hsl
  have hh' := meets_weaken hh (fun _ _ h => h) (R' := fun t x' v => ∃ ld y, t = .Ok ld ∧ v.1 = .done y ∧
      (LinkIs x' v.2 .committed ∧ ShortLine x'.line ∧ HeadFrame s v.2 false y ∧ v.2.l.runBelow = s.l.runBelow) ∧
        2 ≤ y.n ∧ ¬ (y.n = 22 ∧ v.2.l.task matches .keygen _)) (by
    rintro t x' v ⟨hL', hS, ld, y, rfl, hv, -, hf, -, hk⟩
    refine ⟨ld, y, rfl, hv, ⟨hL', hS, hf, hk.at'⟩, by rw [hf.n]; omega, ?_⟩
    rintro ⟨-, e⟩
    rw [hf.t, ht] at e
    exact hmk e)
  refine meets_weaken (landsLate_of_head (K := X.K) (Q' := fun _ x' H'' y => LinkIs x' H'' .committed ∧ ShortLine x'.line ∧
    HeadFrame s H'' false y ∧ H''.l.runBelow = s.l.runBelow) keep _ hh' fun _ _ _ _ q => by rw [q.2.2.1.t, ht]; exact hk0)
    (fun _ _ h => h) ?_
  rintro r x' v ⟨d', w', rfl, hv, y, H'', tk, ⟨hL', hS, hf, hat'⟩, -, -, e⟩
  refine ⟨d', w', rfl, hv, ?_⟩
  rw [e]
  refine ⟨⟨hL'.taken_past tk _, by show H''.l.n ≠ 0; rw [hf.next]; omega, by show H''.bare = false; rw [hf.bare]; exact hb,
    hS⟩, by show H''.l.task = _; rw [hf.t, ht], by show H''.l.party = _; rw [hf.party, hse],
    by show H''.l.start = _; rw [hf.start, hst], by show H''.l.attempts = _; rw [hf.attempts, htr],
    by show H''.l.n = _; rw [hf.next, hf.n, hnk], by show H''.l.runBelow = _; rw [hat', hat],
    by show H''.bare = false; rw [hf.bare]; exact hb, by show H''.keys = _; rw [hf.keys, hk],
    by show H''.runs = _; rw [hf.runs, hr], by show H''.seeds = _; rw [hf.seeds, hsd],
    fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

include gok in
theorem party_spreadList (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task) (hsmall : Small H0.l.task) (hstart : 2 ≤ H0.l.start)
    (hold : H0.l.party ∈ H0.l.task.parties) (htries : H0.l.attempts = ts.length) (hts : ts.length ≤ 255) (hne : ts ≠ [])
    (hmk : ¬ (H0.l.task matches .keygen _))
    (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max)
    (hw : System.Platform.numBits = 64) (hnew : H0.l.task.receiverList = []) (hk0 : H0.l.task.slots = 0) (hsz : H0.l.task.partyList.length ≤ 128) (hts32 : ts.length ≤ 32) :
    ∀ (x : link.Link) (s : Here G) (n : ℕ × ℕ) (xv : OutputShares → Vals) (step : Step) (count : Usize)
      (points : secret.Secret (alloc.vec.Vec field.Fq)),
      PartyAt H0 ts 1 u0 x s → count.val = 1536 * ts.length → n.2 = count.val → n.1 = 0 → (∃ A img, step = .w A img) →
        (if true = true then Audit.Tab Audit.IsQ points.val count.val (fun k => (cut n (xv keep) k).2) else points.val = []) →
        Meets X.toTables (fun x : link.Link => (x.line : Line)) endKind
          («open».spread_and_list field.Fq.Insts.Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener x
            (Array.make 2#usize [wire.Name.W, wire.Name.WListed] (by simp)) points count)
          ((lateP (partyRole X.K) keep (serve d keep) (openBatched H0.l.task H0.l.party n xv 0 step)).run s) x.line
          fun r x' v => PartyAt H0 ts 3 u0 x' v.2 ∧ ∃ vals y, r = core.result.Result.Ok vals ∧ v.1 = Last.done y ∧
            Goods fqLaws vals.val ∧ List.map fqLaws.val vals.val = halfRow halfQ y.1 count.val := by
  intro x s n xv step count points hx hc hn2c hn1 ⟨A, img, hst⟩ hpts
  obtain ⟨hR, ht, hse, hst', htr, hnk, hat, hb, hk, hr, hsd, -, -⟩ := hx
  have hn : n = (0, count.val) := Prod.ext hn1 hn2c
  subst hn hst
  have htr0 : s.l.attempts ≠ 0 := by rw [htr, htries]; exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hcount : 0 < count.val := by rw [hc]; exact Nat.mul_pos (by norm_num) (List.length_pos_of_ne_nil hne)
  have hfew : count.val < 2 ^ 17 := by rw [hc]; omega
  have hg := tab_halfRow_q (by simpa using hpts) (cut (0, count.val) (xv keep)) fun k _ => rfl
  have h := party_spread_and_list gok hw (q' := true) Coordinator.sided_q hR (by decide) (by rw [hat]; simp)
    (by omega) (ht ▸ hmk) (ht ▸ htOk) (ht ▸ hnp) (ht ▸ hsmall) (ht ▸ hnew) (ht ▸ hk0) (ht ▸ hsz) (by rw [hse, ht]; exact hold)
    (by rw [ht, hse, hk]; exact hkeys0) (by rw [hsd, ht, hse, hr]; exact hshows0) (keep := keep) (serve := serve d keep) (xv := xv) (step := .w A img)
    (by simp) wire.Name.W wire.Name.WListed points count hcount (by omega)
    (by simp only [Here.staged]; rw [Link.fields, if_neg htr0, show s.l.n - s.l.start = 1 by omega, hc]
        show (onlineRounds s.l.task s.l.attempts _ _).getD 1 [] = _; rw [htr, htries]; rfl)
    (fun l₁ a b c _ e => by
      rw [Link.fields, if_neg (by rw [b]; exact htr0), show l₁.n - l₁.start = 2 by omega, a, b, htr, htries, hc]; rfl)
    rfl hg.1 (by simpa using hg.2)
  rw [← ht, ← hse]
  simp only [↓reduceIte] at h
  refine meets_weaken h (fun _ _ k => k) ?_
  rintro r x' v ⟨hR', hTF, vals, y, rfl, hy, hgd, hv⟩
  refine ⟨⟨hR', hTF.t.trans ht, hTF.party.trans hse, hTF.start.trans hst', hTF.attempts.trans htr,
    by rw [hTF.n, hnk], hTF.at'.trans hat, by rw [hTF.bare]; exact hb, hTF.keys.trans hk, hTF.runs.trans hr,
    hTF.seeds.trans hsd, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, vals, y, rfl, hy, hgd, hv⟩

theorem party_picks :
    ∀ (x : link.Link) (s : Here G) (r : Row) (A : Mat) (mu : Bytes) (wt : ℕ → Option Digits),
      PartyAt H0 ts 3 u0 x s → ∃ s',
        PartyAt H0 ts 3 (fun τ => if τ < 32 then (wt τ).elim none fun P => Steer.steerOf r X.H A mu P else none, wt, 0)
          x s' ∧
        ∀ (l : Line), exec X.toTables (ExceptT.run (StateT.run (serve d keep (Ask.offsets r A mu wt)) s)) l =
            (Exit.ok (Except.ok
              (fun τ => if τ < 32 then (wt τ).elim none fun P => Steer.steerOf r X.H A mu P else none, s')), l) ∧
          ∀ (τ : ℕ) (P : Digits) (j : Fin 16), τ < 32 → wt τ = some P →
            Sum.inl (Box.Ora.h (take 48 (X.H (points r A mu P j)))) ∈
              pointsAsked X.toTables (ExceptT.run (StateT.run (serve d keep (Ask.offsets r A mu wt)) s)) l := by
  intro x s r A mu wt hx
  have e : (serve d keep (.offsets r A mu wt) : Run G _) = lift (onOra ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
      each 32 fun τ => (wt τ).elim (pure none) (pickOffset r MoulinMajority.hash A mu))) := by
    simp only [serve, onOra_map, onOra_each]
    congr; funext τ; cases wt τ
    · exact (onOra_pure _).symm
    · simp [Option.elim, steer_onOra]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, -⟩ := hx
  refine ⟨s, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
    fun l => ⟨?_, ?_⟩⟩
  · rw [e, exec_lift_onOra, ev_map]
    congr 3
    refine Prod.ext (funext fun τ => ?_) rfl
    dsimp only
    split_ifs with hτ
    · simp only [Fips.ev_each]
      cases wt τ <;> simp [Option.elim, Steer.ev_steer] <;> rfl
    · rfl
  · intro τ P j hτ hwt
    rw [e, pointsAsked_lift_onOra]
    refine List.mem_map.2 ⟨_, ?_, rfl⟩
    rw [oraAsked_map]
    refine oraAsked_each_mem _ 32 _ ⟨τ, hτ⟩ ?_
    simp only [hwt, Option.elim, pickOffset, oraAsked_bind]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    refine oraAsked_each_mem _ 16 _ j ?_
    simp only [oraAsked_map, Fips.ev_each]
    exact List.mem_cons_self ..

include gok in
theorem partyOnlineLaws (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task) (hsmall : Small H0.l.task) (hstart : 2 ≤ H0.l.start)
    (hold : H0.l.party ∈ H0.l.task.parties) (htries : H0.l.attempts = ts.length) (hts : ts.length ≤ 255) (hne : ts ≠ []) (hmk : ¬ (H0.l.task matches .keygen _))
    (hk0 : H0.l.task.slots = 0)
    (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max)
    (hw : System.Platform.numBits = 64) (hnew : H0.l.task.receiverList = []) (hk0 : H0.l.task.slots = 0) (hsz : H0.l.task.partyList.length ≤ 128) (hts32 : ts.length ≤ 32)
    (hnd : ts.Nodup) :
    OnlineLaws Moulin_majority_fullOpenOpener (fun x : link.Link => (x.line : Line)) (partyRole X.K) (LinkRel .committed)
      (PartyAt H0 ts) H0.l.task H0.l.party keep (serve d keep) true ts := by
  refine ⟨fun k u x s h => h.1, party_w1 gok keep H0 ts htOk hnp hsmall hstart hold htries hts hne hmk hk0 hkeys0 hshows0, ?_,
    party_spreadList gok d keep H0 ts htOk hnp hsmall hstart hold htries hts hne hmk hkeys0 hshows0 hw hnew hk0 hsz hts32, party_picks d keep H0 ts,
    party_gv gok d keep H0 ts htOk hnp hsmall hstart hold htries hts hne hmk hkeys0 hshows0 hw hnew hk0 hsz hts32,
    party_acc gok d keep H0 ts htOk hnp hsmall hstart hold htries hts hmk hkeys0 hshows0 hw hnew hk0 hsz hts32 hnd hne⟩
  intro s key A m l
  have e : (serve d keep (.spend key A m) : Run G _) = lift (onOra (digest MoulinMajority.hash (key.pk A) m)) := by
    simp only [serve, digest_onOra]
  rw [e, exec_lift_onOra, Fips.ev_digest]
end Refine.MoulinMajorityFull.Online
