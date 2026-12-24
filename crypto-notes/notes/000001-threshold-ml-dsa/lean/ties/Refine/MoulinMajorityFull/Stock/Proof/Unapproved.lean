import Refine.MoulinMajorityFull.Main.Unsigned
import Refine.MoulinMajorityFull.Stock.Proof.Consent
/-! # A forgery on a message with too few approvals, or with no consent

Two facts stand beside the tie. The task of each signing session of the game is well formed, so it has at least T signers,
and each approval that passed had a context of at most 255 bytes. Suppose that the honest parties that approved a context
and a message are, with the corrupt parties, fewer than T. Then each session on the formatted message has an honest signer
with no approved opening, and a forgery on it wins the game. If no set of signers consented, no session of the game has
signed the message (Proof.Consent), and a forgery wins too. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} {α β B W : Type}

/-- A forgery by the game's verifier on the formatted message of a context and a message with too few approvals. -/
def Unasked {P : Program G} (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop := match o with
  | .inl (.forged h a m σ) => ∃ r, w.HoldsShare k h a r ∧ Verifies g (r.pk g) m σ ∧
      ∃ c y, c.length ≤ 255 ∧ m = formatted c y ∧ Underapproved k w r c y
  | _ => False
/-- A forgery by the game's verifier on a message with no consent of a set of signers. -/
def Unconsented {P : Program G} (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop := match o with
  | .inl (.forged h a m σ) => ∃ r, w.HoldsShare k h a r ∧ Verifies g (r.pk g) m σ ∧ ¬ Consented k w r m
  | _ => False
/-- LostUnsigned, or one of these forgeries. -/
def LostPlain {P : Program G} (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop :=
  LostUnsigned k g o w ∨ Unasked k g o w ∨ Unconsented k g o w

theorem lostPlain_same {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G) (o : Named G)
    (hs : World.Same w v) : LostPlain k g o w ↔ LostPlain k g o v := by
  unfold LostPlain
  have e : Approved w = Approved v := by funext h c y; simp only [Approved, hs.log]
  have u (r : Saved) (c y : Bytes) : Underapproved k w r c y ↔ Underapproved k v r c y := by
    unfold Underapproved
    rw [e]
    simp only [HoldsKey, World.HoldsShare, hs.disk, hs.committees]
  rw [lostUnsigned_same k o hs]
  rcases o with (_ | _ | _ | _) | _ | _ <;> 
    simp only [Unasked, Unconsented, Consented, Starts, u, World.HoldsShare, World.SignsIn, hs.disk, hs.log, hs.committees]

/-! ## The ledger -/
theorem formatted_inj {c y c' y' : Bytes} (hc : c.length ≤ 255) (hc' : c'.length ≤ 255) (e : formatted c y = formatted c' y') :
    c = c' ∧ y = y' := by
  simp only [formatted, List.cons_append, List.nil_append, List.cons.injEq, true_and, Fin.ext_iff, Fin.val_ofNat] at e
  exact List.append_inj e.2 (by omega)
/-- No approval and no opening at host i on the ledger is on m. -/
def Clear (L : Ledger G) (i : Party G) (m : Bytes) : Prop :=
  (∀ x ∈ L.approved, x.1 = i → x.2.2.2 ≠ m) ∧ ∀ x ∈ L.opened, x.1 = i → x.2.2 ≠ m
theorem spend_clear (L : Ledger G) (i : Party G) (m : Bytes) (h : Party G) (p : ℕ) (j : Bool) (nm new : Bytes) (hL : Clear L i m) :
    Clear (L.spend h p j nm new) i m := by
  unfold Ledger.spend; split <;> exact hL
theorem drop_clear (L : Ledger G) (i : Party G) (m : Bytes) (h : Party G) (p : ℕ) (marks : Bytes → Prop) (hL : Clear L i m) :
    Clear (L.drop h p marks) i m := ⟨fun x hx => hL.1 x (List.mem_filter.1 hx).1, hL.2⟩
theorem step_clear (g : Tables) (L : Ledger G) (i : Party G) (c y : Bytes) (e : Logged G) (hL : Clear L i (formatted c y))
    (he : ∀ f c' y', e.call = .approve f c' y' → e.shown = .word true → e.host = i → formatted c' y' ≠ formatted c y) :
    Clear (L.step g e) i (formatted c y) := by
  have h0 : Clear (L.files e) i (formatted c y) := hL
  unfold Ledger.step
  dsimp only
  generalize L.files e = L at h0
  split
  · split_ifs <;> exact h0
  · rename_i f c' y' hc
    split
    · rename_i rep hok _
      exact ⟨fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact he f c' y' hc (of_decide_eq_true hok)
        · exact h0.1 x hx, h0.2⟩
    · exact h0
  · split
    · exact ⟨fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact fun _ e => absurd (List.cons.inj e).1 (by decide)
        · exact h0.1 x hx, h0.2⟩
    · exact h0
  · split_ifs
    · exact drop_clear _ _ _ _ _ _ h0
    · exact h0
  · exact drop_clear _ _ _ _ _ _ h0
  · exact drop_clear _ _ _ _ _ _ h0
  · split <;> exact h0
  · split <;> exact h0
  · split
    · split_ifs
      · exact spend_clear _ _ _ _ _ _ _ _ h0
      · exact spend_clear _ _ _ _ _ _ _ _ h0
      · exact h0
    · exact h0
  · split
    · exact spend_clear _ _ _ _ _ _ _ _ h0
    · exact h0
  · split
    · rename_i o _ _ x _
      have h1 : ∀ (p : Prop) [Decidable p] (z : Party G × Bytes × Bytes), (p → z.1 = i → z.2.2 ≠ formatted c y) →
          Clear (if p then { L with opened := z :: L.opened } else L) i (formatted c y) := fun p _ z hz => by
        split_ifs with hp
        · exact ⟨h0.1, fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hz hp
            · exact h0.2 x hx⟩
        · exact h0
      split <;> exact h1 _ _ fun hp => h0.1 _ hp
    · exact h0
  · exact h0
theorem ledger_clear {P : Program G} {g : Tables} (w : World P g) (i : Party G) (c y : Bytes)
    (h : ∀ e ∈ w.log, ∀ f c' y', e.call = .approve f c' y' → e.shown = .word true → e.host = i → formatted c' y' ≠ formatted c y) :
    Clear w.ledger i (formatted c y) := by
  unfold World.ledger
  generalize w.log = l at h
  induction l with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons e l ih =>
    rw [List.reverse_cons, List.foldl_append]
    exact step_clear g _ i c y e (ih fun e' he' => h e' (List.mem_cons_of_mem _ he')) (h e List.mem_cons_self)
/-- A well-formed task has an honest party outside any set whose honest members of the committee are, with the corrupt ones,
fewer than T. -/
theorem honest_outside (t : Task G) (ht : t.Ok) (A : Party G → Prop)
    (h1 : (Finset.filter A (G.members t.committee \ G.corrupt)).card + (G.members t.committee ∩ G.corrupt).card <
      G.threshold t.committee) :
    ∃ j ∈ t.parties \ G.corrupt, ¬ A j := by
  by_contra all
  push Not at all
  have h2 : (t.parties \ G.corrupt).card ≤ (Finset.filter A (G.members t.committee \ G.corrupt)).card :=
    Finset.card_le_card fun i hi => Finset.mem_filter.2
      ⟨Finset.mem_sdiff.2 ⟨ht.1 (Finset.mem_sdiff.1 hi).1, (Finset.mem_sdiff.1 hi).2⟩, all i hi⟩
  have h3 : (t.parties ∩ G.corrupt).card ≤ (G.members t.committee ∩ G.corrupt).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right ht.1)
  have h4 := Finset.card_sdiff_add_card_inter t.parties G.corrupt
  have h5 := ht.2.2.1
  omega

/-! ## Two facts beside the tie -/
/-- Each approval that passed had a context of at most 255 bytes. -/
def Contexts {P : Program G} {g : Tables} (w : World P g) : Prop :=
  ∀ e ∈ w.log, ∀ f c y, e.call = .approve f c y → e.shown = .word true → c.length ≤ 255
theorem approve_short (pq : QParts B W) (X : Tables) (f c y : Bytes) (box : Box) (s s' : SignerQ B W)
    (h : s.call pq X (.approve f c y) box = .ok (.word true, s')) : c.length ≤ 255 := by
  by_contra n
  simp only [SignerQ.call, Words.word, Words.approve] at h
  split_ifs at h
  all_goals first | omega | (split at h <;> simp at h) | simp at h
theorem contexts_move (k : Kit G) (N : ℕ) (pq : QParts B W) (X : Tables) (u : Fin 3 → Sixty) (x : Move G)
    (w : World (partyQ (G := G) pq) X) (hw : Contexts w) : Contexts (World.move k N (partyQ pq) X u x w).2 := by
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, ro, hedge, c, f⟩ | ⟨h, x, f, c⟩
  · exact hw
  · exact hw
  · simp only [World.move]; split_ifs <;> exact hw
  · simp only [World.move, World.spawn]
    split_ifs
    · split <;> exact hw
    · exact hw
  · simp only [World.move]
    split
    · split_ifs
      · unfold World.take
        split
        · rename_i z s' hr
          split_ifs
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · rintro f' c' y' rfl rfl
              exact approve_short pq X _ _ _ _ _ _ (ok_of_returned hr)
            · exact hw e he
          · exact hw
        · exact hw
      · exact hw
    · exact hw

variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : Approvals.LayerOutput G β → State G → Box.X Bool) (pq : QParts B W)
/-- The task of each signing session of the game is well formed. -/
def Formed (s : State G) : Prop := ∀ y ∈ s.sessions, y.2.1.task.Ok
theorem formed_step {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (x : Move G) (u : Fin 3 → Sixty) (ht : Tied k N fin out last X pq n hist w t)
    (hg : SignTie k N fin out last pq X w t) (hm : Formed t.state)
    (res : Move.Reply x × Beside k N fin out last × List Point) (hres : res ∈ ((fedQ k N fin out last).step X x u t).support) :
    Formed (Beside.state (k := k) (N := N) res.2.1) := by
  intro y hy
  by_cases hxw : ∃ h b o f c, x = .ask h (.openSigning b o) f c
  · obtain ⟨h, b, o, f, c, rfl⟩ := hxw
    obtain ⟨-, hopen⟩ := fed_open_online k last X N fin out h b o f c u t hg.clean res hres
    rcases hopen.2 y hy with hold | ⟨p, rd, hp, -, hdead, hl, ⟨l, e, rid, tsb, hlk, hat, -, -, a, ha, hdd, -⟩, -⟩
    · exact hm y hold
    · obtain ⟨q, hq⟩ : ∃ q, w.proc h = some q := by
        cases hwq : w.proc h with
        | none => exact absurd ((ht.procs h).1.1 hwq) (by simp [hp])
        | some q => exact ⟨q, rfl⟩
      have hR := ht.ready h q p hq hp
      obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.1 (hR.2 b.2 rd hdead hl)
      obtain ⟨rd', hl', -, -, ⟨H, keep, pool, hend, -⟩, -⟩ := hR.1 b.2 rb hrb
      obtain rfl : rd' = rd := Option.some.inj (hl'.symm.trans hl)
      obtain ⟨l', e', a', hlk', same, -, hat', ha', -, -, hdgt, -, hok, -⟩ := hend
      obtain rfl : l' = l := Option.some.inj (hlk'.symm.trans hlk)
      obtain rfl : e' = e := Sum.inr.inj (hat'.symm.trans hat)
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      rw [hdd]
      exact (hdgt.trans same.t.symm : a'.transcript.task = l'.task) ▸ hok
  · obtain ⟨-, hopen⟩ := fed_open k last X N fin out x (fun h b o f c e => hxw ⟨h, b, o, f, c, e⟩) u t hg.clean res hres
    rcases hopen.2 y hy with hold | hF
    · exact hm y hold
    · exact hF.elim

/-- The verdict clause for Unasked. -/
theorem win_unasked (X : Tables) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) X)
    (t : Beside k N (finEnd (G := G)) outEnd (OnBytes.lost 0)) (ht : Tied k N finEnd outEnd (OnBytes.lost 0) X pq n hist w t)
    (hs : Side k N finEnd outEnd (OnBytes.lost 0) pq X w t) (hm : Formed t.state) (hc : Contexts w) (o : Named G)
    (hu : Unasked k X o w) :
    (besideFedCombined k (relayPlain k N finEnd) outEnd).won X o t := by
  rcases o with (⟨h, a, m, σ⟩ | _ | _ | _) | _ | _
  all_goals try exact hu.elim
  obtain ⟨r, hr, hv, c, y0, hc0, rfl, hno⟩ := hu
  by_cases names : NamesMatch t.below
  swap
  · exact won_of_unmatched k N finEnd outEnd X _ t _ rfl (OnBytes.small_tested _ t.2.1).2.1 (Or.inr names)
  have hko := keyOf_of_matches hs.keysMade names
  have clear (i : Party G) (hi : ¬ Approved w i c y0) := ledger_clear w i c y0 fun e he f c' y' ec es eh eq => by
    obtain ⟨rfl, rfl⟩ := formatted_inj (hc e he f c' y' ec es) hc0 eq
    exact hi ⟨e, he, eh, es, f, ec⟩
  refine won_mono k N finEnd outEnd X _ t (won_one_of k N X t _ (.inl (.forged (t.1.placeOf h a) (formatted c y0) σ)) rfl
    fun u d hd => lost_of_wins _ _ _ _ _ (wins_forged _ _ _ _ _ _ _ ?_))
  rw [unapproved_held (hd.trans (HSame.refl _)) _ u u]
  obtain ⟨y, hy, -, hrho, hT⟩ := ht.ledger.shares h a r hr
  have hQ : ∀ y' ∈ t.state.sessions, y'.1 = y.2.1.keyNo →
      ∃ j ∈ y'.2.1.task.parties \ G.corrupt, (j, formatted c y0) ∉ t.held.opened := by
    intro y' hy' hof
    have ok := hm y' hy'
    obtain ⟨x, -, dd, -, -, hseats, a', rec, hrec, ⟨q, hq, e3, -⟩, z, hz, hzof⟩ := ht.ledger.phases y' hy'
    obtain ⟨z', hz', -, hrho', hT'⟩ := ht.ledger.shares x.1 a' rec hrec
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    have hyy := hko z (List.mem_of_getElem? hz) y (List.mem_of_getElem? hy) (hzof.trans hof)
    obtain ⟨i, hi⟩ := ok.2.1
    obtain ⟨q', hq', x', hx', ex, ei, -⟩ := (hseats i).2 hi
    obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans (Option.mem_def.1 hq))
    obtain ⟨j, hj, hja⟩ := honest_outside _ ok (fun i => Approved w (k.host i) c y0) (hno _ (ok.2.1.mono ok.1)
      ⟨x.1, a', rec, hrec, hrho'.symm.trans (hyy.1.trans hrho), hT'.symm.trans (hyy.2.trans hT), x', hx',
        ei.symm.trans (Finset.mem_filter.1 (ok.1 hi)).2, ex.trans e3.symm⟩)
    refine ⟨j, hj, fun hop => ?_⟩
    obtain ⟨yy, -, -, hl⟩ := ht.ledger.opened j _ hop
    exact (clear _ hja).2 _ hl rfl rfl
  show Common.fixed (fun z => X.ora z) (Approvals.unapproved ((t.st.placeOf h a, formatted c y0, σ), u, t.held) t.state) true = 1
  simp only [Approvals.unapproved, hy, Option.elim]
  have hpk : y.2.1.pk (X.ora (.a y.2.1.rho)) = Saved.pk X r := by unfold KeyInfo.pk Saved.pk; rw [hrho, hT]
  have hv' : Common.fixed (fun z => X.ora z) (verify MoulinMajority.hash (Saved.pk X r) (formatted c y0) σ) = PMF.pure True :=
    pmf_eq_pure_of_one _ _ hv
  show Common.fixed (fun z => X.ora z) ((verify MoulinMajority.hash (y.2.1.pk (X.ora (.a y.2.1.rho))) (formatted c y0) σ).bind fun ok =>
    Prog.ret (decide (ok ∧ ∀ y_1 ∈ t.state.sessions, y_1.1 = y.2.1.keyNo → y_1.2.2.1 = formatted c y0 →
      ∃ j ∈ y_1.2.1.task.parties \ G.corrupt, (j, formatted c y0) ∉ t.held.opened))) true = 1
  rw [Common.fixed_bind', hpk, hv', PMF.pure_bind]
  simp only [Common.fixed]
  simp only [true_and, Prod.forall]
  rw [decide_eq_true (fun a d m' mu hmem ha _ => hQ (a, d, m', mu) hmem ha)]
  exact PMF.pure_apply_self _

/-- The verdict clause for Unconsented. -/
theorem win_unconsented (X : Tables) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) X)
    (t : Beside k N (finEnd (G := G)) outEnd (OnBytes.lost 0)) (ht : Tied k N finEnd outEnd (OnBytes.lost 0) X pq n hist w t)
    (hs : Side k N finEnd outEnd (OnBytes.lost 0) pq X w t) (hg : SignTie k N finEnd outEnd (OnBytes.lost 0) pq X w t)
    (hm : Formed t.state) (hc : ConsentTie k N finEnd outEnd (OnBytes.lost 0) pq X w t) (o : Named G)
    (hu : Unconsented k X o w) : (besideFedCombined k (relayPlain k N finEnd) outEnd).won X o t := by
  rcases o with (⟨h, a, m, σ⟩ | _ | _ | _) | _ | _
  all_goals try exact hu.elim
  obtain ⟨r, hr, hv, hno⟩ := hu
  by_cases names : NamesMatch t.below
  swap
  · exact won_of_unmatched k N finEnd outEnd X _ t _ rfl (OnBytes.small_tested _ t.2.1).2.1 (Or.inr names)
  have hko := keyOf_of_matches hs.keysMade names
  obtain ⟨y, hy, -, hrho, hT⟩ := ht.ledger.shares h a r hr
  have hQ : ∀ y' ∈ t.state.sessions, y'.1 = y.2.1.keyNo → t.state.Signed y'.2.1 → y'.2.2.1 ≠ m := by
    intro y' hy' hof hsig e
    have ok := hm y' hy'
    obtain ⟨hop, S, key, K, hSK, hkof⟩ := hg.phases y' hy'
    refine hno ⟨_, _, ok.1, ok.2.1, ok.2.2.1, fun j hj => ?_⟩
    obtain ⟨τ, hτ, rfl, hτ2⟩ := hsig j hj
    obtain ⟨s, st, hz⟩ := hc τ hτ (Finset.mem_sdiff.1 hj).2 m (hτ2 ▸ e ▸ hop)
    obtain ⟨z, z1, zr, zt, zo⟩ := hz S key K (by rw [hτ2]; exact hSK)
    have same := hko z z1 y (List.mem_of_getElem? hy) (zo.trans (hkof.trans hof))
    exact ⟨s, zr.symm.trans (same.1.trans hrho), zt.symm.trans (same.2.trans hT), hτ2 ▸ st⟩
  have hq : fixed (fun z => X.ora z) (adversaryWins false (.forged (St.placeOf t.1 h a) m σ) t.state) = PMF.pure true := by
    refine pmf_eq_pure_of_one _ _ ?_
    have hpk : y.2.1.pk (X.ora (.a y.2.1.rho)) = Saved.pk X r := by unfold KeyInfo.pk Saved.pk; rw [hrho, hT]
    have hv' : fixed (fun z => X.ora z) (verify MoulinMajority.hash (Saved.pk X r) m σ) = PMF.pure True := pmf_eq_pure_of_one _ _ hv
    show fixed (fun z => X.ora z) (adversaryWins false (.forged (t.st.placeOf h a) m σ) t.state) true = 1
    simp only [adversaryWins, hy, Option.elim]
    show fixed (fun z => X.ora z) ((verify MoulinMajority.hash (y.2.1.pk (X.ora (.a y.2.1.rho))) m σ).bind fun ok =>
      (digest MoulinMajority.hash (y.2.1.pk (X.ora (.a y.2.1.rho))) m).bind fun mu =>
        Prog.ret (decide (ok ∧ ∀ y_1 ∈ t.state.sessions, y_1.1 = y.2.1.keyNo → t.state.Signed y_1.2.1 → y_1.2.2.1 ≠ m))) true = 1
    rw [fixed_bind', hpk, hv', PMF.pure_bind, fixed_bind']
    refine bind_eq_one _ _ fun mu _ => ?_
    simp only [fixed]
    simp
    exact fun x x1 e hsig => hQ (_, x, m, x1) e rfl hsig rfl
  refine won_mono k N finEnd outEnd X _ t (won_one_of k N X t _ (.inl (.forged (t.1.placeOf h a) m σ)) rfl
    fun u d hd => lost_of_wins _ _ _ _ _ ?_)
  show fixed _ (Prog.bind ((· || ·) <$> adversaryWins false (.forged (t.1.placeOf h a) m σ) t.state) fun f =>
    f <$> Approvals.unapproved ((t.1.placeOf h a, m, σ), u, d) t.state) true = 1
  rw [fixed_bind', fixed_fmap, hq, PMF.pure_map, PMF.pure_bind, fixed_fmap]
  simp only [Bool.true_or]
  show (PMF.map (Function.const _ true) _) true = 1
  rw [PMF.map_const]
  exact PMF.pure_apply_self _

/-- The program on plain data follows the game beside it for LostPlain. -/
theorem keeps_plainQ (r : Rest) (M : ℕ) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) (fun g o w => LostPlain k g o w) := by
  intro d
  have hstep := keeps_step k N (finEnd (G := G)) outEnd (OnBytes.lost 0) pq r M hk.1 hk hkt hw64 hpq hR d
  refine ⟨fun n w t hist => (Tied k N finEnd outEnd (OnBytes.lost 0) (Tables.of k r d) pq n hist w t ∧
      Side k N finEnd outEnd (OnBytes.lost 0) pq (Tables.of k r d) w t ∧ SignTie k N finEnd outEnd (OnBytes.lost 0) pq (Tables.of k r d) w t ∧
      NamesSeen (Tables.of k r d) hist t) ∧ Formed (Beside.state (k := k) (N := N) (fin := finEnd) (out := outEnd) (last := OnBytes.lost 0) t) ∧
      Contexts w ∧ ConsentTie k N finEnd outEnd (OnBytes.lost 0) pq (Tables.of k r d) w t,
    fun s hc t ht => ⟨⟨tied_first k N finEnd outEnd (OnBytes.lost 0) pq r d s hc t ht, side_first k N finEnd outEnd (OnBytes.lost 0) pq r d s t ht,
      sign_first k N finEnd outEnd (OnBytes.lost 0) pq r d s t ht, names_first k N finEnd outEnd (OnBytes.lost 0) _ s t ht⟩, ?_,
      fun _ h => absurd h List.not_mem_nil, fun τ hτ hj m hop => ?_⟩,
    fun x n w t hist u ⟨ht, hm, hc, hct⟩ hn res hres hst => ?_, fun n w t _ ht => ht.1.1.broke,
    fun a n w t hist ⟨ht, hm, hc, hct⟩ hw => ?_⟩
  · intro y hy
    obtain ⟨x, hx, -⟩ := (tied_first k N finEnd outEnd (OnBytes.lost 0) pq r d s hc t ht).ledger.phases y hy
    exact absurd hx List.not_mem_nil
  · obtain ⟨x, hx, -⟩ := (sign_first k N finEnd outEnd (OnBytes.lost 0) pq r d s t ht).tagged τ hτ hj m hop
    exact absurd hx List.not_mem_nil
  · obtain ⟨e, ht'⟩ := hstep x n w t hist u ht.1 ht.2.1 ht.2.2.2 hn res hres hst
    exact ⟨e, ⟨ht', side_step k N finEnd outEnd (OnBytes.lost 0) pq x u ht.1 ht.2.1 res hres e ht',
      sign_step k N finEnd outEnd (OnBytes.lost 0) pq x u ht.1 ht.2.1 ht.2.2.1 res hres e ht',
      names_step k N finEnd outEnd (OnBytes.lost 0) x u ht.2.2.2 res hres hst⟩,
      formed_step k N finEnd outEnd (OnBytes.lost 0) pq x u ht.1 ht.2.2.1 hm res hres, contexts_move k N pq _ u x w hc,
      consent_step k N finEnd outEnd (OnBytes.lost 0) pq x u ht.1 ht.2.2.1 hct res hres e ht'⟩
  · rcases hw with (hl | hu) | hu | hu
    · exact win_combined k N (Tables.of k r d) pq n hist w t ht.1 ht.2.1 a hl
    · rcases a with o | c | x
      · exact win_unsigned k N (Tables.of k r d) pq n hist w t ht.1 ht.2.1 ht.2.2.1 o hu
      · exact hu.elim
      · exact hu.elim
    · exact win_unasked k N pq (Tables.of k r d) n hist w t ht.1 ht.2.1 hm hc a hu
    · exact win_unconsented k N pq (Tables.of k r d) n hist w t ht.1 ht.2.1 ht.2.2.1 hm hct a hu

/-- The translated Signer follows the game beside it for LostPlain. -/
theorem keeps_plain (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (ok : k.Ok) (tk : k.Takes) (r : Rest) (M : ℕ) (hR : Reach k M) :
    Keeps k N (signerProgram (G := G) E) r M (besideFedCombined k (relayPlain k N finEnd) outEnd) (fun g o w => LostPlain k g o w) :=
  keeps_of_refines (signerProgram_refines hw E hE laws) (fun d s => keyFits hw k tk s)
    (fun g a w v hs h => (lostPlain_same k a hs).1 h)
    (keeps_plainQ k N (qParts E) r M ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR)
/-- The chance of LostPlain on the translated Signer is at most the game's chance behind the relay, plus the stops. -/
theorem transfer_plain (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (ok : k.Ok) (tk : k.Takes) (r : Rest) :
    ∀ (A : Attacker G (Named G)) (v : Common.Gains) M, Reach k M → v.Bounds Move.isOra A → Common.Sends Move.isOra A M →
      chance k N (signerProgram (G := G) E) r (fun g o w => LostPlain k g o w) A ≤
        Common.Game.chance ((Approvals.approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A) +
          (stops v M + clashes k) :=
  transfer_besideCombined k N (signerProgram E) r (relayPlain k N finEnd) outEnd (relayPlain_passes k N _)
    (fun M hR => keeps_plain k N hw E hE laws ok tk r M hR) (besideProgCombined_sc k _ outEnd (beside_sourced k ok N))
end Refine.MoulinMajorityFull.Stock
