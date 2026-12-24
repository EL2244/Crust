import MoulinMajority.Proof.CallWalkEarly
import MoulinMajority.Proof.CallWalkRules
import MoulinMajority.WithoutKeyFile.Proof.GateHand
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : Road.St G} {m : ByteBlame.CoordRuns G} {l : Link G} {t : Task G} {h : ByteBlame.RoundLog G} {i j : Party G} {key : KeyInfo}

def EarlyRule : Prop := Each fun G k g => ∀ (S : List (Party G)) key K i roster name m z, let t : Task G := .batch S.toFinset key K
  Good k g z → S = S.toFinset.sort (· ≤ ·) → Batch t → i ∈ t.signers →
  (∀ key', Linking.Keep.Held z.1 key' name key.committee → key'.rho = key.rho → key'.t = key.t → key' = key) →
  let p := taskOf S K roster name (hashOf g "key" (keyInput g key))
  Gives k g (ByteBlame.coordBeforeCommit key (encode p) (t.plan.party t i) { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 } [] {} {} 0) m z
    fun e m' z' => Good k g z' ∧ (Road.Bad g (key, []) z' ∨ Le m m' ∧ match e with
      | .inl y => Right t y m'
      | .inr (κ, l, h, c) => AtLock g key t i κ l h c m' z')
def BatchRule : Prop := Each fun G k g => ∀ (a : ByteBlame.CorruptReply G) (S : List (Party G)) i K n m z, Good k g z → S = S.toFinset.sort (· ≤ ·) →
  (Task.batch S.toFinset a.key K).Ok → i ∈ (Task.batch S.toFinset a.key K).signers → Gives k g (ByteBlame.batch a S i K n) m z fun y m' z' =>
    Road.Bad g (a.key, y.2.2) z' ∨ Le m m' ∧ ∀ x ∈ y.1, Right (.batch S.toFinset a.key K) x m'
def AfterLock : Prop := Each fun G k g => ∀ S key K (l : Link G) M L c κ word word' given n m z, let t : Task G := .batch S key K
  Good k g z → Batch t → l.task = t → l.party ∈ t.signers → l.n = lockAt t → l.attempts = 0 → l.start = 0 → l.live = 0 → Road.Fitted l M → Written g l M L z →
  (∀ τ, κ.revealed τ ≠ none → τ < t.attempts) → (∃ j v, (j, key, v) ∈ (lt z.2).stored) →
  (∀ j ∈ t.signers \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).isOpen ∧ Locked κ word (L j) z) → let v := ByteBlame.formReply l M word' given
  Gives k g (rest t l.party key word κ (turned (next g l (cutOf l v) v.common)) v c n) m z fun y m' z' =>
    Road.Bad g (key, [(next g l (cutOf l v) v.common).sid]) z' ∨ Le m m' ∧ ∀ x ∈ y.1, Right t x m'
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem wording_rule (b : Batch l.task) (tr : l.attempts = 0) {r M} {Q : Bytes → ByteBlame.CoordRuns G → Road.St G → Prop}
    (u : ∀ word, WordFits l word → Q word m z) : Gives k g (wording key l h r M) m z Q := by
  have fs := batch_fields b tr
  unfold wording
  refine Gives.ite (fun a => ?_) fun a => Gives.ite (fun a' => ?_) fun a' => ?_
  · exact Gives.drawn fun x hx => u x ⟨fun n e => hx.trans (fs _ e).1.symm, fun n e => by have := (fs _ e).2; split_ifs at this <;> omega,
      fun n e => by have := (fs _ e).2; omega⟩
  · exact (yields_oracles F ok law hz (p := call (Ora.a key.rho)) (fun _ => trivial)).map _ _ _
      (u _ ⟨fun n e => absurd (fs _ e).2 a, fun n e => by obtain rfl := (fs _ e).1; exact ⟨_, rfl⟩,
        fun n e => by have := (fs _ e).2; split_ifs at a' <;> omega⟩)
  · exact u _ ⟨fun n e => absurd (fs _ e).2 a, fun n e => absurd (fs _ e).2 a', fun n e => by obtain rfl := (fs _ e).1; exact ⟨_, rfl⟩⟩
theorem end_rule (b : Batch t) {y : Road.Flown G} {word c L} (H : Holding g t h y word) (R : Road.Ready g y.1 t h key y.2.1 c L m z) (two : 2 ≤ h.length)
    (e : l.task = t ∧ l.sid = y.1.sid ∧ l.ditherSalt = y.1.ditherSalt) (free : h.length ≠ lockAt t) :
    Gives k g (ByteBlame.RoundLog.discloseAndReplay l (h ++ [y]) c) m z fun x m' z' => Good k g z' ∧ Le m m' ∧ Right t x m' := by
  obtain ⟨rfl, e2, e3⟩ := e
  refine ending_rule F ok law hz b two (e3 ▸ H.nu two) (R.twins (by omega)) free fun j hj => ?_
  obtain ⟨a1, a2, -, a4⟩ := R.waits j hj
  obtain ⟨w1, w2, -, w4⟩ := R.written.wrote j (H.task ▸ hj)
  exact ⟨a1, a2, w1, R.open H.task (H.n ▸ free) hj, w2.t.trans H.task, w2.rid.trans e2.symm, w2.nu.trans e3.symm, w2.n.trans H.n, w2.tries.trans H.tries, w4, a4⟩
theorem audit_rule (b : Batch t) {y : Road.Flown G} {word c L r p} (H : Holding g t h y word) (R : Road.Ready g y.1 t h key y.2.1 c L m z)
    (three : y.1.n = 3) {Q : Result G → ByteBlame.CoordRuns G → Road.St G → Prop} (found : ∀ x m' z', Good k g z' → Le m m' → Right t x m' → Q (.inl x) m' z')
    (rest : Gives k g p m z Q) : Gives k g (auditStep y.1 h (h ++ [y]) y.2.1 r c p) m z Q := by
  obtain rfl := H.task
  have len : h.length = 3 := H.n.symm.trans three
  have sub {i} (r : i ∈ y.1.task.rounders) : i ∈ y.1.task.parties := mem_olds.1 (List.mem_of_mem_take (List.mem_toFinset.1 r))
  obtain ⟨names, y1, y2⟩ := yields_filterM' (k := k) (g := g) (z := z) (f := fun i => h.fails y.1 i (seedsAt y.1 y.2.1 i))
    (fun i => i ∈ y.1.task.rounders → i ∈ G.corrupt) (y.1.task.rounders.sort (· ≤ ·)) fun i => by
    obtain ⟨v, v1, v2⟩ := fails_yields (h := h) (l := y.1) (i := i) F ok law hz (seedsAt y.1 y.2.1 i)
    refine ⟨v, v1, fun e r => by_contra fun n => ?_⟩
    have hj := mem_sdiff.2 ⟨sub r, n⟩
    obtain ⟨-, at', op, u1, -, a, -, -, -, -, -, ⟨x, f, -, -, fly, -⟩, -, -, u⟩ := R.waits i hj
    obtain ⟨w1, w2, w3, w4, w5⟩ := R.written.wrote i hj
    rw [v2 fun ⟨c, e⟩ hp => ?_] at e; · cases e
    have p2 := w5 _ (octets_mem (by rw [w4, w3, Link.fields, if_pos H.tries, three]; exact (batch_octets b).2.2))
    rw [if_pos (by simp [Field.senders, w1, r])] at p2
    simp only [Piece, w2.n, three, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, w2.audited] at p2
    have sh := List.forall₂_zip p2.2 hp
    refine seed_meets F hz.2.2 b (sub r) u (fun e => by simp [e] at len) r ?_ sh
    exact H.audited c (by simpa using (List.of_mem_zip hp).1)
  unfold auditStep
  obtain ⟨d, y3⟩ := yields_mapM' (k := k) (g := g) (z := z) (f := fun i => (i, ·) <$> (seedsAt y.1 y.2.1 i).mapM fun x => (x.1, ·) <$> dithers y.1 i x.1 x.2)
    (y.1.task.rounders.sort (· ≤ ·)) fun i => by
      obtain ⟨v, hv⟩ := yields_mapM' (k := k) (g := g) (z := z) (f := fun x : ℕ × Bytes => (x.1, ·) <$> dithers y.1 i x.1 x.2) (seedsAt y.1 y.2.1 i)
        fun x => ⟨_, (dithers_yields F ok law hz (x.2, x.1)).map _⟩
      exact ⟨_, hv.map _⟩
  refine y1.then (Gives.ite (fun _ => ?_) fun _ => y3.then (Gives.ite (fun _ => ?_) fun _ => rest))
  · exact found _ _ _ hz (.refl _) ⟨fun i hi => have r := (mem_sort _).1 (y2 i hi).1; ⟨mem_olds.2 (sub r), (y2 i hi).2 r⟩, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩
  · refine Gives.bind ((end_rule F ok law hz b H R (by omega) ⟨rfl, rfl, rfl⟩ (lock_far (by omega))).mono fun x m' z' u => found x m' z' u.1 u.2.1 u.2.2)
theorem flight_rule (b : Batch t) (hi : i ∈ t.signers) (S : Stands' l t h i) {task r c m₀} {f : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    {w : Party G → Option Bytes} (le : Le m₀ m) {Q : Result G → ByteBlame.CoordRuns G → Road.St G → Prop}
    (found : ∀ x m' z', Good k g z' → Le m₀ m' → Right t x m' → Q (.inl x) m' z') {L} (R : Road.Ready g l t h key (cutAll l w) c L m z)
    (ih : ∀ (y : Road.Flown G) word, y.1 = l → Holding g t h y word → Road.Ready g y.1 t h key y.2.1 c L m z →
      Gives k g (ByteBlame.coordBeforeCommit key task (f y.2.2.2 y.2.2.2.list) (y.next g) (h ++ [y]) y.2.2.1 y.2.2.2 c) m z Q) : let M := cutAll l w
    Gives k g (wording key l h r M >>= fun word => taking l (viewOf l h M word) >>= fun u =>
      let h' : ByteBlame.RoundLog G := h ++ [(l, M, viewOf l h M word, u.2.1)]
      let p := ByteBlame.coordBeforeCommit key task (f u.2.1 u.2.1.list) u.1 h' (viewOf l h M word) u.2.1 c
      if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (Road.bodies l.task M) then h'.discloseAndReplay l c >>= fun y => pure (.inl y) else
      if l.n = 3 then auditStep l h h' M r c p else p) m z Q := by
  intro M
  refine Gives.bind (wording_rule F ok law hz (S.task ▸ b) S.tries fun word wf => (taking_yields F ok law hz (S.task ▸ b) _).then ?_)
  let y : Road.Flown G := (l, M, viewOf l h M word, heardAs g l (cutOf l (viewOf l h M word)) (viewOf l h M word).common noWires)
  have H : Holding g t h y word := ⟨S.task, S.seat ▸ t.keepers_subset hi, S.n, S.tries, S.start, S.live, S.last, S.nu, R.fitted, wf, ⟨_, rfl⟩, rfl, S.audited⟩
  refine Gives.ite (fun two => ?_) fun _ => Gives.ite (fun three => ?_) fun _ => ih y word rfl H R
  · have len := S.n.symm.trans two.1
    exact Gives.bind ((end_rule F ok law hz b H R len.ge ⟨S.task, rfl, rfl⟩ (lock_far (by omega))).mono fun x m' z' u =>
      found x m' z' u.1 (le.trans u.2.1) u.2.2)
  · exact audit_rule F ok law hz b H R three (fun x m' z' a u v => found x m' z' a (le.trans u) v) (ih y word rfl H R)
omit hz in
theorem early_rule (b : Batch t) (hi : i ∈ t.signers) (task) (p : PreCommit G (PrepResult G)) : ∀ (h : ByteBlame.RoundLog G) (y : Road.Flown G) word c L m z, Good k g z →
    y.1.party = i → Holding g t h y word → Road.Ready g y.1 t h key y.2.1 c L m z →
    p = (t.plan.party t i).after (gots (h ++ [y])) → Gives k g (ByteBlame.coordBeforeCommit key task p (y.next g) (h ++ [y]) y.2.2.1 y.2.2.2 c) m z fun e m' z' =>
      Good k g z' ∧ (Road.Bad g (key, []) z' ∨ Le m m' ∧ match e with
        | .inl y => Right t y m'
        | .inr (κ, l, h, c) => AtLock g key t i κ l h c m' z') := by
  obtain ⟨j₀, h₀⟩ := honest_nonempty ok.1 b.1
  have fl := F.staged G t ok.1 b
  have stood {h : ByteBlame.RoundLog G} {y : Road.Flown G} {c L m z} (R : Road.Ready g y.1 t h key y.2.1 c L m z) :
      ∃ s f, (t.plan.party t i).after (gots h) = .send s f ∧ h.length ≤ lockAt t := by
    obtain ⟨-, -, -, -, -, a, -, -, -, -, -, ⟨x, f, -, -, v3, -⟩, -⟩ := R.waits j₀ h₀
    obtain ⟨s', f', e⟩ := fl.same _ i _ _ _ (gots_eq ▸ v3)
    exact ⟨s', f', gots_eq ▸ e, (List.length_map ..).symm.trans_le (fl.fly _ _ _ _ e).2.1⟩
  induction p with
  | ask x f => exact x.elim
  | done κ =>
    intro h y word c L m z hz seat H R e
    obtain ⟨s, f, fly, le⟩ := stood R
    have len : h.length = lockAt t := by have := fl.done i _ κ (gots_eq ▸ e.symm); simp at this; omega
    obtain ⟨κ', all⟩ := fl.lock (h.map (·.2.2.2)) (by simpa using len)
    obtain ⟨-, few, pass⟩ := all i s f (gots_eq ▸ fly)
    obtain rfl : κ = κ' := by
      rw [gots_append, PartySteps.after_append, fly, PartySteps.after_fly_cons, PartySteps.after_nil, pass hi] at e; exact PartySteps.done.inj e
    have lock (j) (hj : j ∈ t.signers \ G.corrupt) : c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).isOpen ∧
        Locked κ ((h ++ [y])[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) (L j) z := by
      have hj' := sdiff_subset_sdiff t.keepers_subset (Subset.refl _) hj
      obtain ⟨a1, at', op, u1, -, a, ha, u3, u4, u5, u6, ⟨x, f, v1, v2, v3, -⟩, -⟩ := R.waits j hj'
      obtain ⟨w1, w2, -⟩ := R.written.wrote j (H.task ▸ hj')
      have t' : (L j).task = t := w2.t.trans H.task
      obtain ⟨ls, -, ps⟩ := all j x f (gots_eq ▸ v3)
      refine ⟨a1, at', op.resolve_right fun u => u.1 (w1.symm ▸ (mem_sdiff.1 hj).1), u1, a, ha, u3.trans w1.symm, u4.trans t'.symm,
        t' ▸ u6.trans len, ?_, _, f, v1, v2, ls, (fl.fly j _ x f (gots_eq ▸ v3)).1, ps (mem_sdiff.1 hj).1⟩
      have at' (n : ℕ) (lt : n + 1 < h.length) : (a.transcript.reply (n + 2)).word = ((h ++ [y])[n + 1]?.elim 0 (·.2.2.2.word)) := by
        have e3 := congrArg (·[n]?) u5
        simp only [List.getElem?_drop, List.getElem?_map, Nat.add_comm 1] at e3
        rw [Transcript.reply, List.getD_eq_getElem?_getD, show n + 2 - 1 = n + 1 from rfl, e3, List.getElem?_append_left lt]
        cases h[n + 1]? <;> rfl
      rw [t', wordAt]; unfold lockAt at len
      split_ifs at len ⊢
      exacts [at' 2 (by omega), at' 5 (by omega)]
    obtain ⟨given, view⟩ := H.view
    rw [early_done]
    exact Gives.pure ⟨hz, .inr ⟨.refl _, y.1, y.2.1, L, word, given, H.task, seat, H.n.trans len, H.tries, H.start, H.live, H.fitted, R.written,
      few, R.held, lock, by simp [view], by rw [← view]⟩⟩
  | fail =>
    intro h y word c L m z hz seat H R e
    obtain ⟨s, f, fly, le⟩ := stood R
    have two : 2 ≤ h.length := by have := fl.fail i _ (gots_eq ▸ e.symm); simp at this; omega
    have n := H.n
    rw [early_fail]
    refine Gives.map ((end_rule (l := y.next g) F ok law hz b H R two ⟨H.task, if_neg (show y.1.n ≠ 0 by omega),
      if_neg (show y.1.n + 1 ≠ 2 by omega)⟩ fun len => ?_).mono fun x m' z' u => ⟨u.1, .inr u.2⟩)
    obtain ⟨κ, all⟩ := fl.lock (h.map (·.2.2.2)) (by simpa using len)
    rw [gots_append, PartySteps.after_append, fly, PartySteps.after_fly_cons, PartySteps.after_nil, (all i s f (gots_eq ▸ fly)).2.2 hi] at e
    cases e
  | send s f ih =>
    intro h y word c L m z hz seat H R e
    have S := stands_next F ok b H
    have n0 : (y.next g).n ≠ 0 := by simp [next, Road.took]
    rw [Road.early_fly_eq]
    simp only [n0, if_false, decide_false]
    refine Gives.bind ((reply_rule F ok law hz b H R e.symm).mono fun w m₁ z₁ ⟨g₁, le, a, u⟩ => ?_)
    refine Gives.ite (fun _ => Gives.pure ⟨g₁, .inr ⟨le, a⟩⟩) fun some' => ?_
    obtain ⟨L', R'⟩ := u some'
    refine flight_rule F ok law g₁ b hi (seat ▸ S) le (fun x m' z' a u v => ⟨a, .inr ⟨u, v⟩⟩) R' fun y' word' e' H' R'' => ?_
    refine (ih _ _ _ y' word' c L' m₁ z₁ g₁ (e' ▸ seat) H' R'' ?_).mono fun _ _ _ u => ⟨u.1, u.2.imp_right fun u => ⟨le.trans u.1, u.2⟩⟩
    rw [gots_append (h := h ++ [y]), PartySteps.after_append, ← e, PartySteps.after_fly_cons, PartySteps.after_nil]
omit ok law hz in
theorem earlyRule : EarlyRule := fun G k g ok law S key K i roster name m z => by
  intro t hz sorted b hi one p
  obtain ⟨s, f, e⟩ : ∃ s f, t.plan.party t i = .send s f := ⟨_, _, rfl⟩
  rw [e, Road.early_fly_eq]
  simp only [if_true, decide_true]
  refine Gives.bind ((start_rule (l := { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 }) F ok law hz rfl b sorted one
    rfl rfl).mono fun w m₁ z₁ ⟨g₁, u⟩ => ?_)
  rcases u with bad | ⟨le, a, u⟩
  · exact Gives.steady (I := fun z => Good k g z ∧ Road.Bad g (key, []) z) (fun x z y z' u v =>
      ⟨good_steady F ok law x z y z' u.1 v, u.2.grown (F.frames G k g ok law x z y z' u.1 v).1⟩) ⟨g₁, bad⟩ fun _ _ _ u => ⟨u.1, .inl u.2⟩
  refine Gives.ite (fun _ => Gives.pure ⟨g₁, .inr ⟨le, a⟩⟩) fun some' => ?_
  obtain ⟨L, R⟩ := u some'
  have fly : (t.plan.party t i).after (gots []) = .send s f := (PartySteps.after_nil _).trans e
  refine flight_rule (h := []) F ok law g₁ b hi ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun u => absurd u (by simp), fun _ u => absurd u (notMem_empty _)⟩ le (fun x m' z' a u v => ⟨a, .inr ⟨u, v⟩⟩) R
    fun y word e' H R' => ?_
  refine (early_rule F ok law b hi _ _ [] y word _ L m₁ z₁ g₁ (by rw [e']) H R' ?_).mono
    fun _ _ _ u => ⟨u.1, u.2.imp_right fun u => ⟨le.trans u.1, u.2⟩⟩
  rw [gots_append, PartySteps.after_append, fly, PartySteps.after_fly_cons, PartySteps.after_nil]
end MoulinMajority.WithoutKeyFile.Gate
