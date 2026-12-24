import Refine.Glaze.Proof.Reasons.Yield
import Refine.Glaze.Proof.Carried.Answer
import Refine.Glaze.Proof.Honest.Local
/-! # Reasons in Answer -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Answer
attribute [local irreducible] Yields
variable {Y : Setup} {g : Y.Tables}

/-- A reply is refused for its view, or it names its member. -/
theorem reply_reason {O : Outside} {Γ : Setting} {p : Pool} {t b k ct c l o raw e} (h : Honest.Refuses (p.checkReply O Γ t b k ct c l o raw) e) :
    e = if 72 ≤ raw.length ∧ raw.take 72 = Pool.view (Pool.head O Γ ct c) k o then .party p.set[l]! else .nobody := by
  unfold Pool.checkReply at h
  simp only [Honest.err_bind, Honest.err_except, run_except, Honest.err_need, Honest.err_option, Honest.err_pure, false_or, and_false, exists_false,
    or_false, History.need_ok] at h
  rcases h with w | ⟨_, v, w⟩
  · rw [if_neg w.1, w.2]
  rw [if_pos v]
  rcases w with w | ⟨_, -, w | ⟨_, -, w | ⟨_, -, _, -, _, -, w⟩⟩⟩
  · revert w; cases (Parse.all _ raw).toOption <;> intro w <;> cases w; rfl
  all_goals exact w.2.symm
theorem fold_reason (place : ℕ) (x : ℕ → Run Four) (v : ℕ → Option Abort) (init : Four) : ∀ n,
    (∀ l < n, if l = place then v l = none else (v l = none ∧ ∃ a, (x l).run = some (.ok a)) ∨ ∃ e, v l = some e ∧ (x l).run = some (.error e)) →
    let run := ((List.range n).foldlM (fun sum l => if l = place then pure sum else (sum + ·) <$> x l) init : Run Four).run
    match ((List.range n).map v).findSome? id with
    | none => ∃ a, run = some (.ok a)
    | some e => run = some (.error e)
  | 0, _ => ⟨init, rfl⟩
  | n + 1, h => by
    intro run
    have e : run = ExceptT.run (((List.range n).foldlM (fun sum l => if l = place then pure sum else (sum + ·) <$> x l) init : Run Four) >>=
        fun sum => if n = place then pure sum else (sum + ·) <$> x n) := by simp [run, List.range_succ]
    have ih := fold_reason place x v init n fun l hl => h l (by omega)
    rw [ExceptT.run_bind] at e
    rw [List.range_succ, List.map_append, List.findSome?_append]
    revert ih
    cases ((List.range n).map v).findSome? id <;> intro ih
    swap; · exact e.trans (by rw [show ExceptT.run _ = _ from ih]; rfl)
    obtain ⟨a, ih⟩ := ih
    rw [ih] at e
    have := h n (by omega)
    by_cases c : n = place
    · rw [if_pos c] at this
      simp only [List.map_cons, List.map_nil, List.findSome?_cons, this, id, Option.none_or, List.findSome?_nil]
      exact ⟨a, e.trans (by simp only [if_pos c]; rfl)⟩
    rw [if_neg c] at this
    simp only [if_neg c] at e
    rcases this with ⟨w, b, hb⟩ | ⟨z, w, hb⟩ <;> simp only [List.map_cons, List.map_nil, List.findSome?_cons, w, id, Option.none_or, List.findSome?_nil]
    · exact ⟨a + b, e.trans (show ExceptT.run (_ <$> x n) = _ by rw [ExceptT.run_map, hb]; rfl)⟩
    · exact e.trans (show ExceptT.run (_ <$> x n) = _ by rw [ExceptT.run_map, hb]; rfl)

/-- spoilt gives the outcome of the check of one reply. -/
theorem yields_spoilt {X φ} (hX : ReadsAll X g φ 0) {dl : Public × Ledger Y.G × Vault Y.G} {i : Party Y.ρ} {S f} {p a : Pool}
    {t t' : Toss} {id : B32} {b l : ℕ} {root seed : Dig} {lam c} {j : Party Y.ρ}
    {v : Dig × Fin Y.ρ.K × Score} (hid : p.id = str id) (hb : b < p.blocks) (big : p.blocks * Y.ρ.K < 2 ^ 16) (hl : p.set[l]! = j.val)
    (hr : p.roots[l]! = str root) (hs : t.seed = str seed) (hlam : t.lambda = four lam) (sh : Shadows a p) (st : SameToss t' t)
    (hr' : placeIn a a.roots j = str root) {pick : Pick} (hc : pick.c = chal c) (raw : Bytes) :
    let run := (p.checkReply (programsFor X dl i S f) (Y.numbers X dl.1) t b v.2.1 (str v.1) pick l (field v.2.2) raw).run
    ∃ u, Yields g (spoilt φ a t' b v.2.1 (str v.1) (chal c) (field v.2.2) raw j) u ∧
      ((u = none ∧ ∃ x, run = some (.ok x)) ∨ ∃ e, u = some e ∧ run = some (.error e)) := by
  intro run
  have rr := reply_run (dl := dl) (i := i) (S := S) (f := f) (c := c) (v := v) hX hid rfl hb big hl hr hs hlam hc raw
  have why (e) (w : run = some (.error e)) := reply_reason (e := e) w
  rw [show Pool.head _ (Y.numbers X dl.1) (str v.1) pick = str v.1 from if_pos rfl] at why
  have K16 : Y.ρ.K < 2 ^ 16 := by nlinarith
  have view (x : Heard Y) (hx : heard φ p.blocks raw = some x) : 72 ≤ raw.length ∧
      raw.take 72 = Pool.view (str x.1.1.1) x.1.1.2.1 (field x.1.1.2.2) := by
    obtain ⟨h1, h2, π, h3, -, h5⟩ := anyOf_some hx
    have r2 := (read_of (Γ := Y.numbers X dl.1) rfl x h1 h2 h3).2
    rw [← h5] at r2
    have := congrArg List.length r2
    rw [List.length_take, Honest.view_length (by simp)] at this
    exact ⟨by omega, r2⟩
  rw [spoilt, sh.named.2.2.2]
  split
  · rename_i no
    refine ⟨_, Yields.pure _, .inr ⟨_, rfl, ?_⟩⟩
    rcases rr with ⟨x, hx, T, -⟩ | ⟨-, e, w⟩
    · exact (no (T.1 ▸ view x hx)).elim
    · rw [show run = _ from w, why e w, if_neg no]
  rename_i yes
  replace yes := not_not.1 yes
  rcases eh : heard (Y := Y) φ p.blocks raw with _ | x
  · refine ⟨_, Yields.pure _, .inr ⟨_, rfl, ?_⟩⟩
    rcases rr with ⟨x, hx, -⟩ | ⟨-, e, w⟩
    · rw [eh] at hx; cases hx
    · rw [show run = _ from w, why e w, if_pos yes, hl]
  have same : x.1.1 = v := let ⟨a, b, c⟩ := view_inj (by omega) (by omega) ((view x eh).2.symm.trans yes.2); Prod.ext a (Prod.ext (Fin.ext b) c)
  obtain ⟨P, eP⟩ := det (argued g) _ (noDraw_check x.2 (id, j, root) p.blocks (FullClaim.shown (Γ := Y.G)
    ⟨b * Y.ρ.K + v.2.1, v.1, c, twistAt g seed j (b * Y.ρ.K + v.2.1), lam, v.2.2, x.1.2⟩))
  have tk : Takes g φ id p.blocks root seed lam (b * Y.ρ.K + v.2.1) c j v x ↔ P := by rw [Takes, Checks, eP, pure_true, and_iff_right same]
  refine ⟨if P then none else some (.party j), ?_, ?_⟩
  · rw [Option.elim_some, st.1, hs, cut_str, st.2, hlam, sh.named.1, hid, cut_str, hr', cut_str, same]
    refine Yields.next _ (Yields.look _) (Yields.next P (Yields.argued (noDraw_check _ _ _ _) ?_) (Yields.pure _))
    rw [show (fun e : Fin 256 => (chal c).toList[e.val]!) = c from funext fun e => by simp [chal],
      show (fun e => field.symm (four lam e)) = lam from funext fun e => by simp [four]]
    exact eP
  rcases rr with ⟨y, hy, T, w⟩ | ⟨no, e, w⟩
  · cases eh.symm.trans hy
    exact .inl ⟨if_pos (tk.1 T), _, w⟩
  · exact .inr ⟨_, if_neg fun z => no ⟨x, eh, tk.2 z⟩, by rw [show run = _ from w, why e w, if_pos yes, hl]⟩

theorem sees_answer : Sees (· matches .answer _) := by
  intro Y K g pub dealt s t c hg keys h i S x hx hi p hp a sh seed f y σ' e
  obtain ⟨m, rfl⟩ : ∃ m, x = .answer m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  obtain ⟨id, hd, r, md, z, rs, sz, big⟩ := h.living hi hp
  set O := programsFor (K.X g 0) (dealt i) i S f
  set Γ := Y.numbers (K.X g 0) (dealt i).1
  simp only [Request.call, Signer.step, Signer.onPool, show (s.signers i S).pool = _ from hp, Pool.answer] at e
  obtain ⟨⟨y', p'⟩, e2, w⟩ := Option.map_eq_some_iff.1 e
  clear e
  cases w
  have sb := sh.state.2 (blockIn m)
  rw [show number ((m.drop 32).take 2) = blockIn m from rfl] at e2
  rw [reason, watched, sh.names, sh.named.1]
  by_cases c1 : m.length < 34
  · rw [if_pos c1] at e2 ⊢
    cases e2
    exact ⟨fun _ w => by cases w; exact Yields.pure _, _, Yields.of_eq (by rw [if_neg fun v => by omega]), .some sh⟩
  rw [if_neg c1] at e2 ⊢
  by_cases c2 : m.take 32 = p.id ∧ blockIn m < p.blocks
  swap
  · rw [if_neg c2] at e2
    cases e2
    refine ⟨fun _ w => by cases w; rw [Pool.names, need, if_neg c2]; exact Yields.pure _, _, Yields.of_eq (if_neg fun v => ?_), .some sh⟩
    rw [getElem!_neg a.state _ (by rw [sh.state.1, z.lengths.2.2.2.2]; exact fun l => c2 ⟨v.2.1, l⟩)] at v
    cases v.2.2
  rw [if_pos c2] at e2
  rw [Pool.names, need, if_pos c2]
  have sg := z.stages _ c2.2
  revert sb e2 sg
  rcases a.state[blockIn m]! with _ | _ | _ | ⟨_, _, bd', k', sent'⟩ | _ <;>
    rcases hs : p.state[blockIn m]! with _ | _ | _ | ⟨ys, links, bd, k, sent⟩ | _ <;> intro e2 sb sg <;>
    first
    | exact sb.elim
    | (cases e2; exact ⟨fun _ w => by cases w; exact Yields.pure _, _, Yields.of_eq (by rw [if_neg fun v => by cases v.2.2]), .some sh⟩)
    | skip
  obtain ⟨sb, rfl, rfl⟩ := sb
  obtain ⟨u, e3, w⟩ := Option.map_eq_some_iff.1 e2
  cases w
  refine ⟨fun x w => ?_, _, Yields.of_eq (by rw [if_pos ⟨by omega, c2.1, rfl⟩]), .some (sh.put _ (x := .used) (y := .used) trivial)⟩
  cases w
  obtain ⟨ct, kk, cc, os, rfl, hct, ⟨pick, p1, ce⟩, rfl⟩ : ∃ ct : Dig, ∃ kk : Fin Y.ρ.K, ∃ cc : Chal, ∃ os : Party Y.ρ → Score,
      k' = kk.val ∧ str ct = bd.content ∧ (∃ x ∈ bd.picks[k']!, x.c = chal cc) ∧ sent' = across (G := Y.G) S (fun j => field (os j)) := by
    revert sg; cases hd.stage (blockIn m) <;> simp only [AtStage, false_imp_iff]
    exact fun a => ⟨_, _, _, _, a.1, a.2.1, a.2.2.1, rs ▸ a.2.2.2.1⟩
  obtain ⟨tt, ht⟩ : ∃ tt, p.toss = some tt := Option.ne_none_iff_exists'.1 fun w => by rw [z.early w _ c2.2] at hs; cases hs
  have rd : p.link = .ready := z.tag.2.1.1 (by rw [ht]; rfl)
  have lk := z.link
  rw [rd] at lk
  have op := lk.2 tt ht
  have ta := sh.toss
  rw [ht] at ta
  obtain ⟨t', ht', st⟩ : ∃ t', a.toss = some t' ∧ SameToss t' tt := by revert ta; cases a.toss <;> intro ta <;> cases ta; exact ⟨_, rfl, ‹_›⟩
  have rp : a.replies = p.replies := by rw [Pool.replies, Pool.replies, sh.named.2.1, sh.named.2.2.1]
  rw [ht', rp]
  unfold Pool.release at e3
  rcases er : p.replies.all (m.drop 34) with x' | raw <;> rw [er] at e3
  · cases e3
    unfold Parse.all at er
    split at er <;> cases er
    exact Yields.pure _
  have roots := (z.lines (by rw [rd]; nofun)).1
  have pl {l j} (w : At (G := Y.G) S l j) : a.set.idxOf j.val = l := by
    rw [sh.named.2.1, z.named.2.1, ← w.get (·.val), getElem!_pos (across (G := Y.G) S (·.val)) l (by simpa using w.lt)]
    exact ((members_nodup (G := Y.G) (S := S)).map Fin.val_injective).idxOf_getElem ..
  have pc : (bd'.picks[kk.val]!.elim default (·.c) : Fips204.R) = chal cc := by
    have := sb.picks kk
    rw [show bd.picks[kk.val]! = _ from p1] at this
    revert this
    cases bd'.picks[kk.val]! <;> intro this
    · cases this
    · exact (Option.some.inj this).trans ce
  have one (j : Party Y.ρ) : ∃ u, j ∈ S → ∀ l, At (G := Y.G) S l j → Yields g (spoilt K.φ a t' (blockIn m) kk bd'.content
      (bd'.picks[kk.val]!.elim default (·.c)) (placeIn a (across (G := Y.G) S fun j => field (os j)) j) (placeIn a raw j) j) u ∧
      let run := (p.checkReply O Γ tt (blockIn m) kk bd.content pick l (across (G := Y.G) S fun j => field (os j))[l]! raw[l]!).run
      ((u = none ∧ ∃ x, run = some (.ok x)) ∨ ∃ e, u = some e ∧ run = some (.error e)) := by
    by_cases hj : j ∈ S
    swap; · exact ⟨none, fun w => (hj w).elim⟩
    obtain ⟨l, w⟩ := at_of_mem (G := Y.G) hj
    obtain ⟨u, y1, y2⟩ := yields_spoilt (K.reads g 0 hg) (dl := dealt i) (i := i) (S := S) (f := f) (l := l) (c := cc) (j := j) (v := (ct, kk, os j))
      z.named.1 c2.2 big (by rw [z.named.2.1, w.get]) (by rw [roots, w.get]) op.1.1.symm op.1.2.symm sh st
      (by rw [placeIn, pl w, sh.lines.1, roots, w.get]) ce raw[l]!
    refine ⟨u, fun _ l' w' => ?_⟩
    obtain rfl : l = l' := (pl w).symm.trans (pl w')
    rw [pc, sb.1, ← hct, placeIn, placeIn, pl w, w.get]
    exact ⟨y1, y2⟩
  choose u hu using one
  let v (j : Party Y.ρ) : Option Abort := if j ∈ S.erase i then u j else none
  have own := z.at hi.2.1
  have fold := fold_reason p.place (fun l => p.checkReply O Γ tt (blockIn m) kk bd.content pick l (across (G := Y.G) S fun j => field (os j))[l]! raw[l]!)
    (fun l => (across (G := Y.G) S v)[l]!) links S.card fun l hl => by
      obtain ⟨j, w⟩ := at_of_lt (G := Y.G) hl
      rw [w.get]
      split
      · rename_i q
        have : j = i := Option.some.inj (w.symm.trans (q ▸ own))
        exact if_neg (by simp [this])
      · rename_i q
        rw [show v j = u j from if_pos (Finset.mem_erase.2 ⟨fun e => q ((pl w).symm.trans (by rw [e]; exact pl own)), w.mem⟩)]
        exact (hu j w.mem l w).2
  rw [range_across (G := Y.G) (S := S) (g := v) fun l j w => w.get v] at fold
  refine Yields.over v (Yields.members u fun j hj => ?_) ?_
  · obtain ⟨l, w⟩ := at_of_mem (G := Y.G) (Finset.mem_of_mem_erase hj)
    exact (hu j w.mem l w).1
  simp only [ht, show bd.picks[kk.val]! = _ from p1, orElse, Option.elim_some, Honest.lift_bind, z.card] at e3
  revert fold
  cases (across (G := Y.G) S v).findSome? _root_.id <;> intro fold
  · obtain ⟨sum, fold⟩ := fold
    rcases Honest.err_bind.1 e3 with w | ⟨_, -, w⟩
    · cases fold.symm.trans w
    · rcases Honest.err_bind.1 w with w | ⟨_, -, w⟩
      · exact (Honest.err_need.1 (Honest.err_except.1 w)).2
      · exact (Honest.err_pure.1 w).elim
  · rcases Honest.err_bind.1 e3 with w | ⟨_, w, -⟩
    · cases fold.symm.trans w; rfl
    · cases fold.symm.trans w

end Refine.Glaze.Play
