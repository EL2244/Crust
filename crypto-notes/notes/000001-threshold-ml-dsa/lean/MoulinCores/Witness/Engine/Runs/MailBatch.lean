import MoulinCores.Witness.Engine.Runs.Mail
import MoulinCores.Proof.Engine.Wired

/-! # One batch on the messages of the engine -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Circuits
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Proof.Honest (paddedOf padded_eq world msgOf sums more msg_free entryAt Hits)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {write : ℕ → (F.setting ∅ C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}
  {key : Key} {s : F.Home ∅ C'} {u : (F.setting ∅ C').Real} {k : Program} {n m : ℕ} {g : F.Dg} {hid : (F.setting ∅ C').Table}
  {w : p.Party → F.Index → Vec 6 Fq}

variable (X c write lead back key k g w) in
/-- The batch with its secrets. -/
abbrev truePlan := plan X c k g key.2.1 (blankTable F C') w write lead (back k)
theorem fits_plan (bare : F.tagged = false) (most : 0 < F.most) (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g))
    (rd : ∀ P r y, X.read P r (write r y) = some y) (bk : ReadsBack X c write lead back) : (truePlan X c write lead back key k g w).Fits X.profile := by
  refine ⟨fun ν _ => (if_pos most).trans (by rw [lay]; rfl), reads_none _ _, fun _ _ => trivial, fun k' l h => ?_, fun k' l v y h => ?_,
    fun r y _ _ _ => rd .., bk k g⟩
  · cases k' with
    | short n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
    | low | high => exact absurd h.1 (by simp [bare])
    | _ => exact l.elim
  · cases k' with
    | short n =>
      simp only [plan] at h
      split_ifs at h
      cases h
      exact ⟨⟨_, rfl⟩, shares_fill _ _⟩
    | low | high => cases h
    | _ => exact l.elim
theorem lasting_plan : (truePlan X c write lead back key k g w).lasting = keyStore F C' key := by
  funext k' l; cases k' <;> first | rfl | exact l.elim
theorem gather_congr {G : Setting} [G.Chosen] {u q : G.Plan} (h₁ : u.prog = q.prog) (h₂ : u.rule = q.rule) (h₃ : u.back = q.back) : u.gather = q.gather := by
  funext e o x; cases x <;> simp only [Plan.gather, h₁, h₂, h₃]
theorem post_plan (n rid mc) : Post.post (plan X c k g 0 (blankTable F C') 0 write lead (back k)).prog (plan X c k g 0 (blankTable F C') 0 write lead (back k)).gather write n () rid mc =
    Post.post (truePlan X c write lead back key k g w).prog (truePlan X c write lead back key k g w).gather (truePlan X c write lead back key k g w).write n () rid mc :=
  congrArg (fun z => Post.post _ z write n () rid mc) (gather_congr rfl rfl rfl)
theorem hand_plan (a) : (truePlan X c write lead back key k g w).hand (pick (G := F.setting ∅ C') a fun _ => (default, 0)) = handOf key a := by
  unfold Plan.hand handOf
  congr 1
  funext k' l
  cases k' with
  | short n => simp only [Store.at, plan]; split_ifs <;> rfl
  | low | high => rfl
  | _ => exact l.elim
theorem values_hand (P : (F.setting ∅ C').Program) (rd : ∀ k' x, P.reads k' x = none) (a) : P.Values (handOf key a) :=
  ⟨fun k' x => ⟨zero_mem _, by rw [rd]; rfl⟩, fun k' l => by
    cases k' with
    | short n => show (if n.val = 16 then _ else _) ∈ _; split_ifs; exacts [⟨_, rfl⟩, zero_mem _]
    | low | high => trivial
    | _ => exact l.elim⟩
theorem untargeted (bare : F.tagged = false) {o : F.Order} {L : F.Layout ∅ C'} (x) : (o.program' L).target x = none := by
  by_contra z
  unfold Program.target at z
  split at z
  · next e => exact not_loose bare x ⟨_, _, _, e⟩
  · exact z rfl
theorem view_plan (bare : F.tagged = false) (a) : (truePlan X c write lead back key k g w).prog.inView a = a := funext fun x => if_pos (untargeted bare x)
theorem follows_facts (bare : F.tagged = false) {t a r} (h : (truePlan X c write lead back key k g w).Follows t a r) (x) (hx : (truePlan X c write lead back key k g w).prog.round x ≤ r) :
    let u := truePlan X c write lead back key k g w
    (u.prog.Checked x ∨ (∃ j v, u.prog.role x = .input j v) → a x = u.prog.truth (u.hand t) w a x) ∧
      (u.prog.IsSum (.prog x) → ∃ m, a x = rule F C' x m) := by
  obtain ⟨d, -, h⟩ := h
  replace h := h x hx
  rw [view_plan bare] at h
  refine ⟨?_, fun ⟨_, _, _, _, _, _, e₁, e₂⟩ => ?_⟩
  · rintro ((⟨_, _, e⟩ | ⟨_, _, _, e⟩) | ⟨_, _, e⟩) <;> rw [e] at h <;> exact h
  · cases e₁; rw [e₂] at h; exact ⟨_, h.2⟩
theorem true_of_facts {o : F.Order} {L : F.Layout ∅ C'} {h e M} (ok : F.Ok) (gd : (o.program' L).Good M X.profile) (hV : (o.program' L).Values h)
    (f : ∀ x, ((o.program' L).Checked x ∨ (∃ j v, (o.program' L).role x = .input j v) → e x = (o.program' L).truth h w e x) ∧
      ((o.program' L).IsSum (.prog x) → ∃ m, e x = rule F C' x m)) : (o.program' L).TrueRun h w e := by
  have st (j) : (o.program' L).Stands h w e j := fun x v r => (f x).1 (.inr ⟨j, v, r⟩)
  exact ⟨hV, fun x hx => (f x).1 (.inl hx), fun j _ _ => ⟨trivial, st j⟩, fun cl j φ hc => gd.meets h w e cl j φ hV hc trivial (st j) j φ hc,
    fun _ => gap_zero ok fun j _ => st j, fun r _ _ => tests_hold ok hV r (fun x _ z => (f x).1 (.inl z)) fun x _ => (f x).2⟩
/-- The replies of honest code form a true run. -/
theorem true_of_follows (bare : F.tagged = false) (ok : F.Ok) {M} (gd : (truePlan X c write lead back key k g w).prog.Good M X.profile) {a e}
    (h : (truePlan X c write lead back key k g w).Follows (pick (G := F.setting ∅ C') a fun _ => (default, 0)) e (truePlan X c write lead back key k g w).prog.depth) :
    (truePlan X c write lead back key k g w).prog.TrueRun (handOf key a) w e :=
  true_of_facts ok gd (values_hand _ (reads_none _ _) a) fun x => by
    have := follows_facts bare h x (Depth.unloose gd.shape (not_loose bare x))
    dsimp only at this
    rwa [hand_plan] at this
theorem not_refused (bare : F.tagged = false) (ok : F.Ok) {M} (gd : (truePlan X c write lead back key k g w).prog.Good M X.profile) (a e) :
    ¬ (truePlan X c write lead back key k g w).Refused (pick (G := F.setting ∅ C') a fun _ => (default, 0)) e := by
  rintro (⟨r, -, -, h, bad⟩ | ⟨h, l, bad⟩)
  · refine bad (tests_hold (w := w) ok (values_hand (key := key) _ (reads_none _ _) a) r (fun x hx z => ?_) fun x hx => (follows_facts bare h x hx).2)
    have := (follows_facts bare h x hx).1 (.inl z)
    rwa [hand_plan] at this
  · rw [view_plan bare, hand_plan] at bad
    exact bad ((true_of_follows bare ok gd h).2.2.2.2.1 l)

/-- A wire that reads no reply. -/
def Deaf {G : Setting} {κ : Kind G.H G.σ} (y : G.Wire κ) : Prop := ∀ e, (∀ U t x, y.piece U t x e = y.piece U t x 0) ∧
  (∀ s c, y.carried s c e = y.carried s c 0) ∧ (∀ s c, y.lasting s c e = y.lasting s c 0) ∧ y.const e = y.const 0
theorem deaf_closed {G : Setting} : Wired.Closed (G := G) (fun _ => 0) Deaf where
  pub _ _ _ := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  add a b _ e := by simp only [Wire.add, Pi.add_apply, a e, b e, implies_true, and_self]
  map _ _ a e := by simp only [Wire.map, a e, implies_true, and_self]
theorem Deaf.wire {G : Setting} {κ : Kind G.H G.σ} {y : G.Wire κ} (d : Deaf y) (P : G.Program) (o h e) : P.wire y o h e = P.wire y o h 0 := by
  simp only [Program.wire, d e]
variable (X c write lead back key g hid) in
/-- The term of a signer with no noise. -/
def bare (rid : F.Dg) (a₀ : F.Index) (j : p.Party) : Vec 6 Fq :=
  paddedOf (truePlan X c write lead back key .attempts g 0) hid (fun _ => g) ⟨rid, List.replicate (F.wait (order (F := F) c .attempts g fun _ => g).Fresh) (⟨0, 0, 0, 0⟩, rid)⟩ 0 j (.prog (.terms a₀))
theorem padded_terms (pad : hid.pad = 0) {a₀ : F.Index} (ha : a₀.val = 0) {j} (hj : j ∈ p.signers c) (ν a) (v : (F.setting ∅ C').View)
    (hv : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends) :
    paddedOf (truePlan X c write lead back key .attempts g w) hid ν v a j (.prog (.terms a₀)) = bare X c write lead back key g hid v.rid a₀ j + w j a₀ := by
  let o := order (F := F) c .attempts g fun _ => g
  have has : o.Has .attempts a₀ := ⟨rfl, by simp [o, order, ha]⟩
  have ro := role_terms (L := X.layout o) has
  have one (w ν' a) (v' : (F.setting ∅ C').View) (hv : v'.len + 1 = o.sends) (e : v'.rid = v.rid) :
      paddedOf (truePlan X c write lead back key .attempts g w) hid ν' v' a j (.prog (.terms a₀)) =
      (o.program' (X.layout o)).term (some j) (world (truePlan X c write lead back key .attempts g 0) hid ν v j) [] (.prog (.terms a₀)) +
        o.ownTerm a₀ j ((o.program' (X.layout o)).own j (world (truePlan X c write lead back key .attempts g 0) hid ν v j).toHand (w j)) := by
    have hw : world (truePlan X c write lead back key .attempts g w) hid ν' v' j = world (truePlan X c write lead back key .attempts g 0) hid ν v j := by
      simp only [world, Live.world, Plan.live, e]; rfl
    have wh : (o.program' (X.layout o)).when (.prog (.terms a₀)) = v'.len + 1 := by
      simp only [Program.when, ro, hv]; exact round_uses (x := .terms a₀) has
    have se : j ∈ (o.program' (X.layout o)).senders (.prog (.terms a₀)) := by simp only [Program.senders, ro]; exact hj
    rw [padded_eq]
    refine (if_pos ⟨wh, se⟩).trans ?_
    rw [hw]
    refine congrArg₂ (· + ·) ((congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)) (privately_terms has ..)
    · show (o.program' (X.layout o)).term _ _ _ _ = _
      simp only [Program.term, ro, Program.linear, List.map_map]
      refine congrArg _ (congrArg _ (List.map_congr_left fun i _ => ?_))
      have d : Deaf ((o.coreWire (C := ∅) (C' := C') a₀ i).map fun _ => Order.place i) := fun e => by
        simp only [Wire.map, (all_coreWire (o := o) deaf_closed (fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩) a₀ i
          (fun z => (z ⟨has, rfl⟩).elim)).1 e, implies_true, and_self]
      simp only [Function.comp, d.wire _ _ _ (Program.before _ _ _)]
    · refine (if_neg (by rintro ⟨_, ⟨⟩⟩)).trans (sum_eq_zero fun l _ => ?_)
      rw [Proof.Honest.tab_pad]
      simp [Table.mix, pad, plan, blankTable, SeedEngine.signed]
  rw [one w ν a v hv rfl, bare, one 0 _ 0 ⟨v.rid, List.replicate _ _⟩ (congrArg (· + 1) List.length_replicate) rfl, ownTerm_own, ownTerm_own, Pi.zero_apply, Pi.zero_apply, zero_add]
  exact (add_left_comm ..).trans (add_comm ..)

theorem rule_zero (a : F.Index) : rule F C' (.terms a) (fun _ => 0) = fun _ => (flat p : Fq) := funext fun i => by
  have : ∑ _j : p.Party, ((0 : Vec 6 Fq) i).val = 0 := sum_eq_zero fun _ _ => ZMod.val_zero
  show ((2 * ∑ _j : p.Party, ((0 : Vec 6 Fq) i).val + 2 ^ (p.r - 4) + p.T + 2 ^ (p.r - p.r₂)) / (2 * 2 ^ (p.r - p.r₂)) % 2 ^ p.r₂ : ℕ) = (flat p : Fq)
  rw [this, mul_zero, zero_add, flat]
variable (X c write lead back key k n g hid) in
/-- The state after batch `n`, on the noises `y₀`. -/
structure AfterMail (a₀ : F.Index) (y₀ : p.Party → Pair) (a : F.Sources × F.Values) (rid : F.Dg) (s : F.Home ∅ C') (out : F.Dg × F.Values)
    (s' : F.Home ∅ C') (u' : (F.setting ∅ C').Real) : Prop where
  before : Waiting c key n.succ hid s' u'
  run : ∃ salt w, ∃ y : (F.setting ∅ C').Outs, let P := (truePlan X c write lead back key k g w).prog
    P.TrueRun (handOf key a) w out.2 ∧ s'.orders = s.orders ++ [order c k g salt] ∧ out.1 = rid ∧
    (k = .attempts → out.2 (.terms a₀) = (fun _ => (flat p : Fq)) ∧ ∀ j ∈ p.signers c, s'.noise (n, 0) j = modq (y₀ j).1) ∧
    ∀ j ∈ p.signers c, ∃ r, s'.results j n = some r ∧ r.shown = P.showing j out.2 (fun x => some (out.2 x)) ∧ ∀ κ o z, (∀ v, P.out κ o = some v → v.wire.slot = z) →
      ((r.held κ o).map (·.point)).getD 0 = (F.kind κ).pts.fill ((F.kind κ).slot z) C'.1 (((P.out κ o).map fun z => P.wire z.wire none (handOf key a) out.2).getD 0) (y κ o) j
  book : let r := reqOf F c k ((s.batch g).getD n)
    s'.desk.book.requests = s.desk.book.requests ++ [r] ∧ s'.desk.book.tries = s.desk.book.tries + (if k = .attempts then 1 else 0) ∧
    (k = .attempts → (n, 0) ∈ s'.desk.book.rounded) ∧
    ∀ j ∈ p.signers c, loc s'.desk.book j = loc (((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j) j
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ s'.batch = update s.batch rid (some n)

theorem mail_batch (J : Joined X m) (plain : F.tagged = false) (good : X.profile.Ok X.matching) {a₀ : F.Index} (ha : a₀.val = 0) (y₀ : p.Party → Pair) {a rid}
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (h : Waiting c key n hid s u) (new : ∀ o ∈ s.orders, o.program ≠ k) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (name : ∀ salt, hash (.name (.inl (order c k g salt))) = rid) (src : hid.src rid C' = a) (dg : s.batch rid = none) (pad : hid.pad = 0)
    (chain : ∀ r d e, (hash (.chain r d e)).1 = d) (off : Misses X c hash k g rid)
    (zero : k = .attempts → ∀ j ∈ p.signers c, bare X c write lead back key g hid rid a₀ j + image key.1.2 (y₀ j) = 0) :
    Meet false (lawWith (onMail X hash N H T key) (mailBatch X c write lead back k n g) (s, u)) fun x =>
      AfterMail X c write lead back key k n g hid a₀ y₀ a rid s x.1 x.2.1 x.2.2 := by
  have most : 0 < F.most := ha ▸ a₀.2
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne' : (F.preparers c).toList ≠ [] := by simpa using (ne.mono roles.1).ne_empty
  refine (mail_draws h).seq fun ⟨salt, x⟩ ⟨b₁, b₂, d, e, hx, _, hd⟩ => ?_
  dsimp only at hx hd ⊢
  subst hx
  let tb := hid.mix (blankTable F C')
  let I (l : List p.Party) (t : F.Dg × (p.Party → p.Party → F.Mac)) (u' : (F.setting ∅ C').Real) (w : p.Party → F.Index → Vec 6 Fq) : Prop :=
    (∃ d' ru, u' = { u with count := b₂, salt := d', stood := e, runs := ru } ∧ (∀ j ∉ l, d' j = d j) ∧
      ∀ j ∈ l, ru j (n + 1) = .joining ((truePlan X c write lead back key k g w).live salt j ⟨rid, []⟩)) ∧ (l ≠ [] → t.1 = rid) ∧
    ∀ j ∈ l, ∀ v ∈ F.preparers c, v ≠ j → t.2 j v = tb.join rid j v
  refine (startsOn (s := { s with salts := b₁ }) (E := F.mailPorts ∅ C') (h := parties X hash) (g₁ := g) (salt := salt) J.profile most y₀ h.keyed.1 h.sizes new
    (fun j => h.idle j n le_rfl) room free (fun j hj => (hd j hj).1) (fun t j y => (y.1, update t.2 j y.2)) (g, 0) I
    ⟨⟨d, u.runs, rfl, fun _ _ => rfl, nofun⟩, fun z => (z rfl).elim, nofun⟩ fun l j t u' w hj hl ⟨⟨d', ru, hu, hd', hru⟩, _, mc⟩ => ?_).seq
    fun ⟨t, s₂, u₂⟩ ⟨w, ⟨⟨d', ru, hu, _, hru⟩, hr, mc⟩, B, os, ru', no, hs, same, lst, lo, run⟩ => ?_
  · subst hu
    have tbl (P) : Real.table { u with count := b₂, salt := d', stood := e, runs := ru } P = tb := by
      simp only [Real.table, h.known.1, h.known.2.1]; rfl
    refine ⟨(rid, fun v => if v ∈ F.preparers c ∧ v ≠ j then tb.join rid j v else 0), fun w' => { u with
      count := b₂, salt := update d' j none, stood := e
      runs := put ru j (n + 1) (.joining ((truePlan X c write lead back key k g (update w j w')).live salt j ⟨rid, []⟩)) }, fun w' => ⟨?_,
        ⟨_, _, rfl, fun i hi => ?_, fun i hi => ?_⟩, fun _ => rfl, fun i hi v hv ne => ?_⟩⟩
    · erw [lawWith_call]
      have pa : X.profile.parse (.inl (order c k g salt)) = some ⟨(truePlan X c write lead back key k g 0).prog, salt, (truePlan X c write lead back key k g 0).source⟩ :=
        (if_pos most).trans (by rw [lay]; rfl)
      simp only [parties, engine, pa]
      rw [if_pos ⟨hj, (hd' j hl).trans (hd j hj).2.2.1, trivial, by
        rw [(hd j hj).2.2.2, h.known.2.2, ← lasting_plan (X := X) (c := c) (write := write) (lead := lead) (back := back) (k := k) (g := g) (w := 0)]
        exact (fits_plan (key := key) (w := 0) (lead := lead) (back := back) plain most lay rd bk).needs,
        fun k x a z => (nomatch (reads_none _ _ k x).symm.trans z), fun k x _ z => by erw [reads_none] at z; cases z⟩]
      refine congrArg PMF.pure ?_
      simp only [name, tbl, (hd j hj).2.1, Plan.live, lasting_plan]
      congr 5
      · exact (update_self j w' w).symm
      · funext k x; erw [reads_none]; rfl
      · funext k x; erw [reads_none]; rfl
      · rw [h.known.2.2]
    · simp only [List.mem_append, List.mem_singleton, not_or] at hi
      exact (update_of_ne hi.2 ..).trans (hd' i hi.1)
    · by_cases z : i = j
      · subst z; exact Proof.Honest.put_self ..
      · rw [Proof.Honest.put_ne _ z, hru i (by simpa [z] using hi)]
        simp only [Plan.live, plan, update_of_ne z]
    · by_cases z : i = j
      · subst z; simp [hv, ne]
      · exact (congrFun (update_of_ne z ..) v).trans (mc i (by simpa [z] using hi) v hv ne)
  dsimp only at hu hr mc hs ⊢
  obtain ⟨j₀, hj₀⟩ := id ne
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  let q := truePlan X c write lead back key k g w
  have gd : q.prog.Good (X.matching q.prog) X.profile := (good.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  have sr : tb.src rid = pick (G := F.setting ∅ C') a fun _ => (default, 0) := by rw [← src]; rfl
  have tbl : u₂.table q.prog = tb := by subst hu; simp only [Real.table, h.known.1, h.known.2.1]; rfl
  have ps := Post.posts_on (p := q) (hid := hid) (ν := salt) (s₀ := u₂) (n := n + 1) (rid := rid) (mac := t.2)
    (Z := fun l d e => d = rid ∧ (k = .attempts → (order (F := F) c k g fun _ => g).sends ≤ l → e (.terms a₀) = fun _ => (flat p : Fq))) rfl tbl (fun _ _ _ _ => rfl)
    (acts (N := N) (H := H) (T := T) (key := key) (s := s₂)) J.setting gd (fits_plan plain most lay rd bk) (fun e => by erw [sr]; exact not_refused plain J.frame gd a e)
    (fun r d e _ z => by rw [z.1]; exact off _ e) (fun v e o z _ ev ho ⟨z₁, z₂⟩ => ⟨(chain ..).trans z₁, fun hk l => ?_⟩) (untargeted plain)
    ⟨rfl, fun _ l => absurd l (Nat.not_succ_le_zero _)⟩ (fun j hj v hv z => by rw [tbl]; exact mc j (mem_toList.2 hj) v hv z)
    fun j hj => by rw [hu]; exact hru j (mem_toList.2 hj)
  swap
  · subst hk
    have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [order, ha]⟩
    have ro : q.prog.role (.terms a₀) = _ := role_terms has
    have r2 : q.prog.round (.terms a₀) = (order (F := F) c .attempts g fun _ => g).sends := round_uses (x := .terms a₀) has
    by_cases l₁ : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends
    · refine (if_pos (by rw [r2, l₁])).trans ((if_pos ⟨_, _, _, _, _, _, rfl, ro⟩).trans ?_)
      have c0 : Order.cells (p := p) 0 = 0 := by unfold Order.cells; split_ifs <;> simp; rfl
      have mz : ∀ j, (o j).msg (.prog (.terms a₀)) = 0 := fun j => by
        rw [msg_free ho gd.shape (by simp only [Program.when, ro, r2, l₁]) (by simp only [Program.owner, ro])]
        split_ifs with hj
        · simp only [Program.senders, ro] at hj
          erw [padded_terms pad ha hj salt e v l₁]
          rw [ev, ((run j (mem_toList.2 (roles.1 hj)) hj).2 rfl a₀ ha).1]
          erw [zero rfl j hj]
          simp only [Program.cut, ro, c0]
        · rfl
      simp only [mz]
      exact rule_zero a₀
    · exact (if_neg (by rw [r2]; omega)).trans (z₂ rfl (by omega))
  refine Meet.seq (Φ := fun x => x.2.1 = s₂ ∧ Post.Same u₂ x.2.2 ∧ (x.1.1 = rid ∧ (k = .attempts → (order (F := F) c k g fun _ => g).sends ≤ q.prog.last → x.1.2 (.terms a₀) = fun _ => (flat p : Fq))) ∧
      ∃ out : p.Party → (F.setting ∅ C').Result, q.Passed (tb.src rid) rid x.1.2 (fun j => some (out j)) ∧
        ∀ j ∈ q.prog.targets, x.2.2.runs j (n + 1) = .passed rid (out j) ∧ (out j).digest = x.1.1)
    (by
      rw [law_toMail, hr ne', post_plan (key := key) (w := w)]
      exact .map (.of_all fun r hr => ⟨rfl, ps r hr⟩)) fun ⟨r, s₃, u₃⟩ ⟨e₃, sm, ⟨dr, fl⟩, out, pa, ru₃⟩ => ?_
  dsimp only at e₃ sm dr fl pa ru₃ ⊢
  subst e₃ hs hu
  have lo' (j) (hj : j ∈ p.signers c) := (lo j).trans (if_pos ⟨mem_toList.2 (roles.1 hj), hj⟩)
  refine (collectsOn (s := { ({ s with salts := b₁ } : F.Home ∅ C') with
      toFront := { ({ s with salts := b₁ } : F.Home ∅ C').book B with orders := os, runs := ru' }, noise := no }) (n := n)
      (r := reqOf F c k ((s.batch g).getD n)) (g := rid) (out := out) (by simp [Front.book, lst.2.1, ← h.sizes.2]) dg rfl
    (fun j hj => ⟨(run j (mem_toList.2 (roles.1 hj)) hj).1, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]), by
      erw [lawWith_call]; exact congrArg (fun z => PMF.pure (Run.result z, u₃)) (ru₃ j (roles.1 hj)).1, (ru₃ j (roles.1 hj)).2.trans dr⟩) ne).seq
    fun x ⟨B', rs, hx, same', ro, lo₂, res⟩ => .ret ?_
  rw [hx]
  obtain ⟨fo, eq, g', y, sh, ou⟩ := pa
  rw [sr] at fo eq sh ou
  rw [show q.prog.span = q.prog.depth from congrArg (q.prog.depth + ·) (Depth.flat _ (.inl plain))] at fo
  rw [← eq, view_plan plain, hand_plan] at sh ou
  refine ⟨⟨⟨same'.1.trans (same.1.trans h.keyed.1), h.keyed.2⟩, ⟨by simp [Front.book, lst.1, h.sizes.1], ?_⟩,
      fun j hj => ⟨(hd j hj).1, sm.2.2.2 ▸ (hd j hj).2.1⟩, fun j m hm => ?_,
      ⟨same'.2.1.trans (same.2.1.trans h.still.1), same'.2.2.1.trans (same.2.2.1.trans h.still.2.1),
        same'.2.2.2.1.trans (same.2.2.2.trans h.still.2.2.1), h.still.2.2.2⟩, sm.1.trans h.known.1, sm.2.1.trans h.known.2.1, sm.2.2.1.trans h.known.2.2⟩,
    ⟨salt, w, fun κ o => if (q.prog.out κ o).isSome then y κ o else 0, true_of_follows plain J.frame gd fo, lst.1, dr,
      fun hk => ⟨fl hk ?_, fun j hj => ((run j (mem_toList.2 (roles.1 hj)) hj).2 hk a₀ ha).2⟩,
      fun j hj => ⟨out j, (res j n).trans (if_pos ⟨hj, rfl⟩), ?_⟩⟩,
    ⟨same'.2.2.2.2.1.trans lst.2.1, same'.2.2.2.2.2.trans lst.2.2, ro, fun j hj => ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n _)⟩,
    fun j m hm => (res j m).trans (if_neg fun z => hm z.2), rfl⟩
  · exact (congrArg List.length (same'.2.2.2.2.1.trans lst.2.1)).trans (by simp [h.sizes.2])
  · refine (congrArg (·.status m) (lo₂ j)).trans ?_
    have ne : m ≠ n := by omega
    have := h.idle j m (by omega)
    split_ifs with hj
    · refine (congrArg (·.status m) (loc_pass_congr (lo' j hj) n _)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) ((lo j).trans (if_neg fun z => hj z.2))).trans this
  · subst hk
    exact le_trans (Depth.sends _ rfl) (Proof.Honest.depth_le_last q.prog)
  · rw [Option.some.inj (ou j ⟨roles.1 hj, notMem_empty _⟩)]
    refine ⟨rfl, fun κ o sl hsl => ?_⟩
    cases z : q.prog.out κ o with
    | none => simp [z, Points.fill]
    | some v =>
      have := (Proof.fills _ _ (F.kind κ).pts _ ((F.kind κ).isSlot v.wire.slot) C'.1 _ (y κ o)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh κ o v z) j trivial
      simpa [z, ← hsl v z] using this

end MoulinCores.Run.Honest
