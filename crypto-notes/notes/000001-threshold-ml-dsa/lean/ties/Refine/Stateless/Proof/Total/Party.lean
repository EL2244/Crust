import Refine.Stateless.Proof.Total.RunLate
import Refine.Stateless.Proof.Total.RunLinks
import Refine.Stateless.Proof.LinkDecode
/-! # A party's answers return on all bytes -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

/-- The messages of a delivery are short. -/
def Short (x : Stateless.Carried) : Prop := ∀ m ∈ x.1, ∀ y ∈ m, y.length < 2 ^ 30
theorem readCarried_short (x y : Bytes) (c : Stateless.Carried) (h : readCarried.run x = some (c, y)) : Short c := by
  obtain ⟨a, _, ha, h⟩ := run_bind h
  obtain ⟨_, _, -, h⟩ := run_bind h
  cases h
  refine (mapM_all (P := fun m : Option Bytes => ∀ y ∈ m, y.length < 2 ^ 30) (fun u v m h => ?_) _ ha).2
  obtain ⟨n, _, -, h⟩ := run_bind h
  split at h
  · cases h; simp
  · rw [← bind_pure_comp] at h
    obtain ⟨b, _, hb, h⟩ := run_bind h
    cases h
    rintro _ ⟨⟩
    exact (string_le hb).trans_lt (by norm_num)
  · cases h
theorem readAsked_short {x : Bytes} {z : Asked} (h : readAsked x = some z) : match z with
    | .start .. => True
    | .next _ d => Short d
    | .replay _ _ ds => ∀ d ∈ ds, Short d := by
  obtain ⟨_, _, -, h⟩ := run_bind (whole_some h)
  obtain ⟨k, _, -, h⟩ := run_bind h
  split at h
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; cases h; trivial
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, hd, h⟩ := run_bind h; cases h; exact readCarried_short _ _ _ hd
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, hd, h⟩ := run_bind h; cases h
    exact (times_all readCarried_short hd).2
  · cases h
/-- The facts and the messages of a reply fit its encoding. -/
def Replied (y : link.Reply) : Prop :=
  (∃ told, List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) y.report.val told ∧ told.length ≤ 2 ^ 16) ∧
    ∀ o ∈ y.signature :: y.out.val, ∀ m ∈ o, m.val.length < 2 ^ 31
def Sent (a : Std.Array (Option Buf) 3#usize) : Prop := ∀ m ∈ a.val, ∀ y ∈ m, y.val.length < 2 ^ 30
theorem put_sent {β : Type} {P : β → Prop} (a : Std.Array (Option Buf) 3#usize) (h : Sent a) (i : Usize) (hi : i.val < 3)
    (v : Buf) (hv : v.val.length < 2 ^ 30) {f : Std.Array (Option Buf) 3#usize → Result β} (hf : ∀ b, Sent b → f b ⦃ P ⦄) : (do
      massert (i < 3#usize)
      let (x, back) ← Array.index_mut_usize a i
      let b ← Array.update (back x) i (some v)
      f b) ⦃ P ⦄ := by
  have : a.val.length = 3 := a.property
  step
  step as ⟨x, back, ex, eb⟩
  step as ⟨b, e⟩
  refine hf b fun m hm => ?_
  rw [e, eb, Array.set_val_eq, Array.set_val_eq, List.set_set] at hm
  exact (List.mem_or_eq_of_mem_set hm).elim (h m) fun e => by rintro _ ⟨⟩; cases e; exact hv

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys} {r : party.Run}
theorem encrypt_reply_ret (L : Links) (r : party.Run) (hp : ∀ j < 3, (r.parties.val[j]!).val < 4) (out : Std.Array Buf 3#usize)
    (h : Small out) (due : Std.Array Bool 3#usize) : party.Run.encrypt_reply r k out due ⦃ y r' =>
      (∃ s, r' = { r with sent := s } ∧ Sent s) ∧ Sent y.out ∧ y.report.val = [] ∧ y.signature = none ⦄ := by
  unfold party.Run.encrypt_reply party.Run.encrypt_reply_loop link.Reply.Insts.CoreDefaultDefault.default
  rw [bind_tc_ok]
  refine spec_bind (index_loop _ (fun _ (y : Std.Array (Option Buf) 3#usize × link.Reply) => Sent y.1 ∧ Sent y.2.out ∧
    y.2.report.val = [] ∧ y.2.signature = none) (fun y => Sent y.1 ∧ Sent y.2.out ∧ y.2.report.val = [] ∧ y.2.signature = none)
    _ _ _ (by simp) (by simp [Sent]) ?_ ?_) ?_
  · rintro i it it' ⟨a, y⟩ hi en ⟨h1, h2, h3⟩
    have hi : i.val < 3 := hi
    simp only [party.Run.encrypt_reply_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b⟩
    split
    · step with at_bang as ⟨j, ej⟩
      have : j.val < 4 := ej ▸ hp _ hi
      step as ⟨key⟩
      step as ⟨nm⟩
      step with at_ret as ⟨m, hm⟩
      have := h m hm
      step with L.encrypt key nm r.view r.me j m.deref (by simpa using this) as ⟨c, lc⟩
      rw [clone_vec _ fun _ => rfl, bind_tc_ok]
      refine put_sent a h1 i hi c (by simp at lc; omega) fun a' s1 => put_sent _ h2 i hi c (by simp at lc; omega) fun o s2 => ?_
      exact (spec_ok _).2 ⟨_, rfl, s1, s2, h3⟩
    · exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
  · rintro it it' ⟨a, y⟩ en h
    simp only [party.Run.encrypt_reply_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨a, y⟩ ⟨h1, h2⟩
  simp only [Std.uncurry_apply_pair, Round.wipe_array]
  exact (spec_ok _).2 ⟨⟨a, rfl, h1⟩, h2⟩
omit [nunatak_stateless.Ext] in
theorem replied {y : link.Reply} (o : Sent y.out) (s : ∀ m ∈ y.signature, m.val.length < 2 ^ 29)
    (t : ∃ told, List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) y.report.val told ∧ told.length ≤ 2 ^ 16) :
    Replied y := ⟨t, fun x hx m hm => by
  rcases List.mem_cons.1 hx with rfl | hx
  exacts [(s m hm).trans (by norm_num), (o x hx m hm).trans (by norm_num)]⟩

/-- The end of a round: the messages are sealed, and the facts reported. -/
theorem seals_ret (C : Ctx O T K e k) {w g} (f : Firm O K e w g r) (x : Result (Res _ × party.Run))
    (hx : x ⦃ y r' => Next O K e w g r y r' ⦄) : (do
      let (r1, y) ← (do let (y, r1) ← x; ok (r1, y))
      let cf ← core.result.Result.Insts.CoreOpsTry.branch y
      match cf with
      | .Continue val1 =>
        let (out, due) := val1
        let i ← r1.round + 1#usize
        let (reply, r2) ← party.Run.encrypt_reply { r1 with round := i } k out due
        let v ← party.Run.reported r2 k
        let i1 := alloc.vec.Vec.len r2.report
        if r2.done then
          let (o, o1) := core.option.Option.take r2.signature
          ok (.Ok { reply with report := v, signature := o, done := true }, { r2 with reported_until := i1, signature := o1 })
        else ok (.Ok { reply with report := v }, { r2 with reported_until := i1 })
      | .Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual link.Reply
          (core.convert.FromSame Abort) residual
        ok (r2, r1) : Result (Res link.Reply × party.Run)) ⦃ y r' => ∀ z, y = .Ok z → Inv O K e r' ∧ Replied z ⦄ := by
  have := usize_big
  obtain ⟨⟨y, r1⟩, rfl, h1⟩ := spec_imp_exists hx
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  refine tried (fun ⟨out, due⟩ ey => ?_) fun b _ => by simp [passes]
  obtain ⟨st, rd, P, sm⟩ := h1 _ ey
  have f1 := f.move st
  obtain ⟨b, ⟨told, ht, lt⟩, sg⟩ := P.told f1
  have := f1.size
  step as ⟨i, ei⟩
  step with encrypt_reply_ret C.L { r1 with round := i } f1.party out sm as ⟨z, r2, s, e2, hs, ho, hr, hg⟩
  subst e2
  step with reported_spec C.R C.hm C.hk { r1 with round := i, sent := s } told f1.hold.session.2.2.2.1 ht (by omega) as ⟨v, hv⟩
  have tv : ∃ told, List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) v.val told ∧ told.length ≤ 2 ^ 16 :=
    ⟨_, hv.imp fun _ _ h => h.1, by simp; omega⟩
  rw [← rd, ← ei] at P
  split <;> rename_i c
  · refine (spec_ok _).2 ?_
    rintro _ ⟨⟩
    exact ⟨⟨⟨w, g, f1.move (by constructor <;> rfl), P.move r1.view i s _ none (.inr ⟨c, rfl⟩)⟩, hs⟩, replied ho sg tv⟩
  · refine (spec_ok _).2 ?_
    rintro _ ⟨⟩
    exact ⟨⟨⟨w, g, f1.move (by constructor <;> rfl), P.move r1.view i s _ _ (.inl rfl)⟩, hs⟩, replied ho (by simp [hg]) tv⟩
theorem step_ret (C : Ctx O T K e k) (S : Steps O K e k) (Rd : Rounds T O K e k) (h : Inv O K e r) (d : link.Delivery) {x}
    (hd : IsCarried d x) (hx : Short x) : party.Run.step r k d ⦃ y r' => ∀ z, y = .Ok z → Inv O K e r' ∧ Replied z ⦄ := by
  obtain ⟨⟨w, g, f, P⟩, hs⟩ := h
  have := f.size
  unfold party.Run.step
  split
  · simp
  rename_i c
  step with Rd.opens r d x hd f.party (by omega) hx fun m hm y hy => (hs m hm y hy).trans (by norm_num) as ⟨y, _⟩
  refine tried (fun p _ => ?_) fun b _ => by simp [passes]
  refine spec_bind (C.L.next _ _) fun v _ => ?_
  have f' : Firm O K e w g { r with view := v } := f.move (by constructor <;> rfl)
  have R := round_ret C S f' (by simpa using c) p r.view (P.move v r.round r.sent r.reported_until _ (.inl rfl))
  simp only [Round.wipe_array]
  split <;> rename_i role
  · rw [if_pos role] at R; exact seals_ret C f' _ R
  · rw [if_neg (by simp [role])] at R; exact seals_ret C f' _ R
  · rw [if_neg (by simp [role])] at R; exact seals_ret C f' _ R
theorem start_ret (C : Ctx O T K e k) (s : link.Session) (l : Slice link.Given) {l'} (hl : List.Forall₂ IsOffered l.val l') :
    party.Run.start k s l ⦃ y => ∀ z, y = .Ok z → Inv O K e z.1 ∧ Replied z.2 ⦄ := by
  refine start_cases C.R C.hm C.hk s l l' 0 0 hl _ (fun _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp)
    fun g w view a r F _ B => ?_
  obtain ⟨hold, rfl, -⟩ := B.holding
  obtain ⟨⟨-, role, words, -, ⟨which, sa, sb, rfl, new⟩, pa, pb, pr⟩, ⟨-, p, hp, ex⟩, wd⟩ := B.adder
  obtain ⟨r0, u0, s0, n0, d0⟩ := B.empty
  have ex' := exchanges_exact p hp
  rw [ex, spec_ok] at ex'
  have f : Firm O K e which.val g r := ⟨hold, B.xi2, B.plan, wd, ex', F⟩
  have A := new_total (Runs.keyed C.R) which r.role r.words sa sb a.index_a a.index_b a.r f.items.2.2
    (fun h => pa fun c => by simp [c, Has] at h) (fun h => pb fun c => by simp [c, Has] at h) pr
  rw [new, spec_ok] at A
  have G : Geared which.val { r with adder := a } .fresh := A
  have q : Quiet r := ⟨r0, s0⟩
  unfold startTail
  rw [role_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => Small y.2.1 ∧ Phase O K e which.val g 0 { r with adder := y.1 }) ?_ ?_
  · split <;> rename_i c
    · step with deal_round_total C.W (Runs.keyed C.R) A.1 as ⟨a1, h1, s1⟩
      step with dealt_total h1 as ⟨u, a2, lu, h2, s2⟩
      step with plane_bytes_ret u 0#usize (by omega) (by simp) as ⟨y, ly⟩
      refine put_out _ small_new 2#usize (by simp) y (by omega) fun b hb => ?_
      step as ⟨due⟩
      exact ⟨hb, .dealer d0 (of_decide_eq_true c) (by omega) q (G.put h2 (s1.trans s2))⟩
    · exact (spec_ok _).2 ⟨small_new, .early d0 (by simpa using c) (by omega) q
        ⟨by simp [B.rest.2.1], by simp [B.rest.2.2.1]⟩ G (by omega)⟩
  rintro ⟨a1, out, due⟩ ⟨sm, P⟩
  step with encrypt_reply_ret C.L { r with adder := a1 } f.party out sm as ⟨z, r2, s, e2, hs, ho, hr, hg⟩
  subst e2
  rintro _ ⟨⟩
  exact ⟨⟨⟨_, g, f.move (by constructor <;> rfl), n0 ▸ P.move r.view r.round s r.reported_until _ (.inl rfl)⟩, hs⟩,
    replied ho (by simp [hg]) ⟨[], hr ▸ .nil, by simp⟩⟩
theorem through_ret (C : Ctx O T K e k) (S : Steps O K e k) (Rd : Rounds T O K e k) : ∀ (ds : List link.Delivery) {xs},
    List.Forall₂ IsCarried ds xs → (∀ x ∈ xs, Short x) → ∀ y : party.Run × link.Reply, Inv O K e y.1 → (ds = [] → Replied y.2) →
      through k ds y ⦃ u => ∀ z, u = .Ok z → Inv O K e z.1 ∧ Replied z.2 ⦄
  | [], _, _, _, y, h, h' => (spec_ok _).2 (by rintro _ ⟨⟩; exact ⟨h, h' rfl⟩)
  | d :: ds, _, .cons hd hl, hx, y, h, _ => by
    rw [through]
    step with step_ret C S Rd h d hd (hx _ (by simp)) as ⟨z, r', hz⟩
    cases z with
    | Ok z => exact through_ret C S Rd ds hl (fun x m => hx x (by simp [m])) _ (hz z rfl).1 fun _ => (hz z rfl).2
    | Err a => simp

/-- The claims on which totality rests: they are proved in other files. -/
structure Rests (O : Oracles) (T : Streams) : Prop where
  (W : Words64) (R : Runs O) (D : Draws T) (answers : Answers T)
  keys : ∀ b, keys.Keys.decode b ⦃ y => ∀ k, y = .Ok k → ∃ K e, K.Z.mac = O.mac ∧ HoldsKeys K e k ⦄
  steps : ∀ K e k, K.Z.mac = O.mac → HoldsKeys K e k → Steps O K e k ∧ Rounds T O K e k
/-- The party holds keys of the model, and its cached run keeps the invariant. -/
def Good (O : Oracles) (x : party.Party) : Prop :=
  ∃ K e, K.Z.mac = O.mac ∧ HoldsKeys K e x.keys ∧ ∀ r ∈ x.cache, Inv O K e r
variable (G : Rests O T) {x : party.Party}
include G
theorem asked_ret (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e x.keys) (hc : ∀ r ∈ x.cache, Inv O K e r) {rq req}
    (h : link.Request.decode rq = ok (.Ok req)) : asked T x req ⦃ u => ∀ z, u = .Ok z → Inv O K e z.1 ∧ Replied z.2 ⦄ := by
  have C : Ctx O T K e x.keys := ⟨G.W, G.R, G.D, hm, hk, links G.R G.D⟩
  obtain ⟨S, Rd⟩ := G.steps K e _ hm hk
  have a := (reads G.W).request rq
  rw [h, spec_ok] at a
  cases ez : readAsked (bytes rq.val) with
  | none => rw [ez] at a; exact a.elim
  | some z =>
    rw [ez] at a
    have sh := readAsked_short ez
    cases req <;> cases z <;> try exact False.elim a
    · exact start_ret C _ _ (by rw [deref_val]; exact a.2)
    · simp only [asked]
      split
      · simp
      split
      · simp
      rename_i r c _
      exact through_ret C S Rd _ (.cons a.2 .nil) (by simpa using sh) _ (hc r c) (by simp)
    · simp only [asked]
      step with start_ret C _ _ (by rw [deref_val]; exact a.2.1) as ⟨y, hy⟩
      cases y with
      | Ok y => exact through_ret C S Rd _ a.2.2 sh y (hy y rfl).1 fun _ => (hy y rfl).2
      | Err b => simp
theorem answer_ret (h : Good O x) (rq ctx msg : Slice U8) (hl : rq.val.length < 2 ^ 40) :
    party.Party.answer x rq ctx msg ⦃ _ x' => Good O x' ∧ x'.keys = x.keys ⦄ := by
  obtain ⟨K, e, hm, hk, hc⟩ := id h
  have none : Good O ⟨x.keys, none⟩ := ⟨K, e, hm, hk, by simp⟩
  obtain ⟨a0, a⟩ := G.answers x rq ctx msg hl
  obtain ⟨y, ey, hy⟩ := spec_imp_exists ((reads G.W).request rq)
  cases y with
  | Err b =>
    rw [a0 (by cases c : readAsked (bytes rq.val) <;> [rfl; (rw [c] at hy; exact hy.elim)])]
    exact (spec_ok _).2 ⟨h, rfl⟩
  | Ok req =>
    obtain ⟨af, a⟩ := a req ey
    rcases ef : formed (bytes ctx.val) (bytes msg.val) with _ | ap
    · rw [af ef]; exact (spec_ok _).2 ⟨h, rfl⟩
    obtain ⟨a1, a2⟩ := a ap ef
    by_cases c : ∃ m ∈ names x req, m ≠ ap
    · rw [a1 c]; exact (spec_ok _).2 ⟨h, rfl⟩
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (asked_ret G hm hk hc ey)
    have a3 := a2 u (fun m hm => by_contra fun n => c ⟨m, hm, n⟩) eu
    cases u with
    | Err b =>
      dsimp only at a3
      rw [a3, spec_ok]
      split_ifs
      exacts [⟨h, rfl⟩, ⟨none, rfl⟩]
    | Ok z =>
      obtain ⟨i, ⟨told, ht, lt⟩, sz⟩ := hu z rfl
      refine spec_mono (a3 told ht (by omega) sz) ?_
      rintro ⟨_, _⟩ ⟨rfl, -⟩
      exact ⟨⟨K, e, hm, hk, fun r hr => by split at hr <;> cases hr; exact i⟩, rfl⟩
theorem reached_good (h : Reached x) : Good O x := by
  induction h with
  | @decode b x h =>
    have : party.Party.decode b ⦃ y => ∀ x, y = .Ok x → Good O x ⦄ := by
      unfold party.Party.decode party.Party.new
      refine spec_bind (G.keys b) fun y hy => tried (fun k ek => ?_) fun a _ => by simp [passes]
      obtain ⟨K, e, hm, hk⟩ := hy k ek
      simp only [bind_tc_ok, spec_ok]
      rintro _ ⟨⟩
      exact ⟨K, e, hm, hk, by simp⟩
    rw [h, spec_ok] at this
    exact this x rfl
  | @answer _ rq ctx msg _ _ _ hl h ih => have := answer_ret G ih rq ctx msg hl; rw [h, spec_ok] at this; exact this.1
  | @named z rq ctx msg _ _ _ hl h ih =>
    obtain ⟨⟨y, x'⟩, e, a⟩ := spec_imp_exists (answer_ret G ih rq ctx msg hl)
    have : party.Party.answer_named z rq ctx msg ⦃ _ x' => Good O x' ⦄ := by
      unfold party.Party.answer_named
      rw [e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · exact (spec_ok _).2 a.1
      · exact spec_bind (answers_ret G.W G.R _ rq hl) fun _ _ => (spec_ok _).2 a.1
    rwa [h, spec_ok] at this
  | forget _ ih => obtain ⟨K, e, hm, hk, -⟩ := ih; exact ⟨K, e, hm, hk, by simp⟩

/-- Total.answer. -/
theorem total_answer (x) (rq ctx msg : Slice U8) (h : Reached x) (hl : rq.val.length < 2 ^ 40) :
    party.Party.answer x rq ctx msg ⦃ _ => True ⦄ ∧ party.Party.answer_named x rq ctx msg ⦃ _ => True ⦄ ∧
    ∀ a, party.Party.stop_notice x rq a ⦃ _ => True ⦄ := by
  have a := answer_ret G (reached_good G h) rq ctx msg hl
  refine ⟨spec_mono a fun _ _ => trivial, ?_, fun b => stop_notice_ret G.W G.R x rq b hl⟩
  unfold party.Party.answer_named
  step with a as ⟨y, x'⟩
  split
  · simp
  · step with answers_ret G.W G.R _ rq hl
/-- Total.kept. -/
theorem total_kept (x) (h : Reached x) : ∀ r ∈ x.cache, r.me = x.keys.me ∧ (listing r.session).Valid ∧
    r.parties = r.session.roles ∧ 1 ≤ r.exchanges.val ∧ r.exchanges.val ≤ 6 ∧ r.round.val ≤ r.exchanges.val + 7 ∧
    (∀ m ∈ r.sent.val, ∀ y ∈ m, y.val.length < 2 ^ 30) ∧
    (∃ told, List.Forall₂ IsTold r.report.val told ∧ told.length ≤ 2 ^ 16) ∧
    ∀ b h r', r.role ≠ .Dealer → r.round.val = r.exchanges.val + 3 → party.Run.unmask r x.keys b = ok (.Ok h, r') →
      h.val.length = 64 * r.words.val ∧ ∀ y ∈ h.val, y.val < if (listing r.session).attempts then 16 else 8 := by
  obtain ⟨K, e, hm, hk, hc⟩ := reached_good G h
  intro r hr
  obtain ⟨⟨w, g, f, P⟩, hs⟩ := hc r hr
  have sz := f.size
  refine ⟨UScalar.eq_of_val_eq (f.hold.session.2.2.2.1.trans hk.me.1.symm), f.valid, f.hold.session.2.2.1, by omega, sz.2.1,
    (P.told f).1, hs, (P.told f).2.1, fun b v r' role rd eu => ?_⟩
  have L : Geared w r .last := by
    cases P with
    | dealer _ a => exact absurd a role
    | early _ _ _ _ _ y => rwa [evalAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at y
    | ready _ _ _ c => omega
    | opened _ _ _ _ _ _ c => omega
    | ended _ _ c => exact absurd (c.resolve_right (by omega)) role
  have := unmask_ret ⟨G.W, G.R, G.D, hm, hk, links G.R G.D⟩ f role L b
  rw [eu, spec_ok] at this
  exact this.2 v rfl
/-- Total.chains. -/
theorem total_chains (x) (h : Reached x) : ∃ K e, K.Z.mac = O.mac ∧ HoldsKeys K e x.keys ∧ ∀ r ∈ x.cache, r.role ≠ .Dealer →
    r.done = false → r.signature = none ∧ K.Fits (listing r.session) e ∧ ∃ g, let s := listing r.session; let L := setting O K s e g; let E := r.exchanges.val
    if r.round.val ≤ E + 3 then Begun s (L 0 0) r ∧ r.report.val = [] ∧ r.other_coins.val.length ≤ 2 ^ 10 ∧
      r.dealer_coins.val.length ≤ 2 ^ 10 ∧ (E + 2 ≤ r.round.val → s.attempts → ∃ dealt, IsDealt (L 0 dealt) r.dealer_tags.val)
    else ∃ w1 dealt, if r.round.val = E + 4 ∨ r.role = .Second then r.round.val ≤ E + 5 ∧ Ready s (L w1 dealt) [] [] r
      else r.round.val ≤ E + 6 ∧ ∃ m z, (L w1 dealt).step7 m = .ok z ∧ Ready s (L w1 dealt) z.2.2 z.2.1 r := by
  obtain ⟨K, e, hm, hk, hc⟩ := reached_good G h
  refine ⟨K, e, hm, hk, fun r hr role d => ?_⟩
  obtain ⟨⟨w, g, f, P⟩, -⟩ := hc r hr
  cases P with
  | dealer _ a => exact absurd a role
  | early _ _ b q c _ t => exact ⟨q.2, f.fits, g, by rw [if_pos b]; exact ⟨f.begun role 0 0, q.1, c.1, c.2, t⟩⟩
  | ready w1 dealt _ b s y =>
    exact ⟨s, f.fits, g, by rw [if_neg (by omega)]; exact ⟨w1, dealt, by rw [if_pos (b.imp_right And.left)]; exact ⟨by omega, y⟩⟩⟩
  | opened w1 dealt m z _ a b s e y =>
    exact ⟨s, f.fits, g, by
      rw [if_neg (by omega)]
      exact ⟨w1, dealt, by rw [if_neg (by simp [a]; omega)]; exact ⟨by omega, m, z, e, y⟩⟩⟩
  | ended _ c => simp [d] at c
/-- Total.replies. -/
theorem total_replies (x rq req r reply) (h : Reached x) (hd : link.Request.decode rq = ok (.Ok req))
    (ha : asked T x req = ok (.Ok (r, reply))) :
    (∃ told, List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) reply.report.val told ∧ told.length ≤ 2 ^ 16) ∧
    ∀ o ∈ reply.signature :: reply.out.val, ∀ m ∈ o, m.val.length < 2 ^ 31 := by
  obtain ⟨K, e, hm, hk, hc⟩ := reached_good G h
  have := asked_ret G hm hk hc hd
  rw [ha, spec_ok] at this
  exact (this _ rfl).2

end Refine.Stateless.Total
