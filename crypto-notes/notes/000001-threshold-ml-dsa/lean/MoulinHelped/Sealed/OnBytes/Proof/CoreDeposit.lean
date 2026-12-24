import MoulinHelped.Sealed.OnBytes.Proof.CoreReplyA
import MoulinHelped.Sealed.OnBytes.Proof.CoreMasked
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v th : Dig} {H : Hist G}
theorem flat_load {g : Fix G} {K recs} (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) (len : H.length + 1 = lockAt t + 2) (k k') :
    (msgAt D g K recs t x H).entry k = (msgAt D g K recs t x H).entry k' := by
  rcases s.cases ad with v | ⟨-, -, bs, c, s', k₀, p, -, res, w, hd, sn, al⟩
  · have := v.1; omega
  obtain ⟨-, en, -⟩ := (tail_at (D := D) (g := g) (K := K) ad H c p k₀ w _ hd).1 (by omega)
  rw [show msgAt D g K recs t x H = s'.body c.own by rw [msgAt, sn]; rfl]; exact en ..
/-- The pad on the first context of a deposit. -/
theorem pad_named {g : Fix G} {s : Mid G} {rid S} (hi : i ∉ G.corrupt) (mi : i ∈ S) (n : s.named.lookup rid = some v) :
    s.padAt g true i (some rid) v S = padOver i S (lined g s.keys i rid) .online + known g s.keys i v S := by
  have sum (F : Party G → Vals) : ((others S i).map F).sum = ∑ j ∈ S.erase i, F j := by
    rw [others, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  have z : nth (0 : Lane) = 0 := funext fun k => by unfold nth; split_ifs <;> rfl
  unfold Mid.padAt padFrom padOver known
  rw [if_pos mi, sum, sum, ← sum_add_distrib]
  refine sum_congr rfl fun j mj => ?_
  have ne := (mem_erase.1 mj).1
  by_cases c : j ∈ G.corrupt
  · simp only [Mid.lane, lined, c, or_true, if_true, update_self, z]
    split_ifs <;> simp <;> rfl
  · simp only [Mid.lane, lined, c, hi, or_self, if_false, n, and_self, if_true, z]
    by_cases l : i < j
    · simp only [l, if_true, update_self, add_zero]
      rw [show pairOf i j = (i, j) from Prod.ext (min_eq_left l.le) (max_eq_right l.le)]; rfl
    · have l' : j < i := lt_of_le_of_ne (not_lt.1 l) ne
      simp only [l, l', if_true, if_false, update_self, neg_zero, add_zero]
      rw [show pairOf i j = (j, i) from Prod.ext (min_eq_right l'.le) (max_eq_left l'.le)]; rfl
namespace Both
/-- The last list of the load holds the open entries of the honest holders. -/
theorem Inv.listed (h : w.Inv m) (A : Apart w.s.seen) {e u} (a : w.At j t x th (e :: H)) (ps : w.Passed j t x th (e :: H)) (rd : OnBytes.ready (w.A t x (e :: H)).2)
    (au : w.At j t x u H) (bu : Before w.s.seen u th) : w.B.Whole .view u (taggers t (H.length + 1)) ∧ H.length + 1 = lockAt t + 2 ∧
      ∀ k ∈ t.holders \ G.corrupt, ∃ y, w.Spoke u k y ∧ ∀ l, e.1.list k = y.entry l := by
  obtain ⟨mj, -, sn, pv⟩ := ps e H rfl
  have len := (ready_stage a.admits sn rd).1
  have ne : H ≠ [] := fun c => by rw [c] at len; unfold lockAt at len; split at len <;> simp at len
  have wu := (pv u bu).1.resolve_left ne
  obtain ⟨own, tags⟩ := (pv u bu).2 _ (last_load a.admits sn rd).1
  refine ⟨wu, len, fun k mk => ?_⟩
  by_cases c : k = j
  · subst c
    refine ⟨_, (h.opened A au ne wu (wu k (mem_sdiff.2 ⟨mj, a.2.1⟩))).1, fun l => ?_⟩
    rw [show w.word t x H = _ from (sn.word a.admits).1]
    exact (own rfl).trans (flat_load a.admits sn len ..)
  have md := tags k (mem_erase.2 ⟨c, (mem_sdiff.1 mk).1⟩) (mem_sdiff.1 mk).2
  obtain ⟨y, s, ey⟩ := h.tags.said _ _ _ _ md
  refine ⟨y, s, fun l => ((back_said ..).symm.trans ey).trans ?_⟩
  rcases h.tags.true _ _ _ s with ⟨t', x', H', a', -, sn', rfl, -⟩ | ⟨v₀, t', x', th', H', _, ts, msg, X, bg, -, ld, -⟩
  swap; · exact (Led.ne_tied A bg.seen ld au.2.2.2).elim
  have sn' : w.Sent t' x' H' := sn'.resolve_right fun rd => by have := h.tags.echo _ _ _ _ md _ _ _ a'; rw [echoAt, if_pos rd] at this; cases this
  obtain ⟨rfl, -, -, eH⟩ := a'.2.2.2.across A au.2.2.2
  rw [show w.word t' x' H' = _ from (sn'.word a'.admits).1]
  exact flat_load a'.admits sn' (by rw [← len]; simpa using congrArg List.length eH) ..
/-- All processes that pass the last reply of one session hold one key less its mask: Lemma 3. -/
theorem Inv.masked (hG : G.Ok) (h : w.Inv m) (A : Apart w.s.seen) {e c} (a : w.At j t x th (e :: H)) (ps : w.Passed j t x th (e :: H)) (rd : OnBytes.ready (w.A t x (e :: H)).2)
    (ec : (w.A t x (e :: H)).2.phases 0 = some c) (good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid) {j' t' x' th' H' c'} (a' : w.At j' t' x' th' H')
    (ps' : w.Passed j' t' x' th' H') (er : x'.rid = x.rid) (ec' : (w.A t' x' H').2.phases 0 = some c') (rd' : OnBytes.ready (w.A t' x' H').2) : maskedOf c' = maskedOf c := by
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a'.2.2.2 er.symm
  obtain _ | ⟨e', H'⟩ := H'
  · exact ((sent_nil a'.admits).unready a'.admits rd').elim
  obtain ⟨g, hg, ln⟩ := good
  obtain ⟨u, au, bu⟩ := a.tail
  obtain ⟨u', au', bu'⟩ := a'.tail
  obtain ⟨wu, len, l⟩ := h.listed A a ps rd au bu
  obtain ⟨wu', len', l'⟩ := h.listed A a' ps' rd' au' bu'
  obtain rfl := h.chain A hg ln au au' er (by omega) (fun c => by rw [c] at len; unfold lockAt at len; split at len <;> simp at len) wu wu'
  refine masked_eq hG a'.admits a.admits (ps' _ _ rfl).2.2.1 (ps _ _ rfl).2.2.1 rd' rd (fun k mk => ?_) _ ec' _ ec
  obtain ⟨y, s, p⟩ := l k mk
  obtain ⟨y', s', p'⟩ := l' k mk
  cases s.symm.trans s'
  exact (p' k).trans (p k).symm
/-- The deposit meets no other use of its context, and its context is the first one of the session. -/
theorem Inv.deposited (hG : G.Ok) (h : w.Inv m) (A : Apart w.s.seen) {e c} (a : w.At j t x th (e :: H)) (ps : w.Passed j t x th (e :: H)) (rd : OnBytes.ready (w.A t x (e :: H)).2)
    (ec : (w.A t x (e :: H)).2.phases 0 = some c) (good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid) (ev : v = base w.g (.hash (.deposit x.rid (slotted (maskedOf c)))))
    (r : (.inl (.deposit x.rid (slotted (maskedOf c))), v) ∈ w.s.seen) : w.s.Serves v (.inl x.rid) ∧ (w.s.deposited x.rid v).named.lookup x.rid = some v ∧
      Inv { w with s := w.s.deposited x.rid v } m := by
  refine ⟨fun y my e => ?_, ?_, ?_⟩
  · rcases h.pads.uses y my with ⟨rid, k, u, q⟩ | ⟨k, f, S, n, own, -, q, -⟩
    · rw [e] at q; cases Heard.Apart.eq A q r; exact u
    · obtain ⟨v₀, _, _, _, _, _, _, _, _, _, bg, -, sm, -⟩ := h.pads.record _ _ f q
      rw [e] at sm; exact (sm.ne_deposit A bg.seen r).elim
  · unfold Mid.deposited; dsimp only; split_ifs with n
    · obtain ⟨v₁, u⟩ := Option.isSome_iff_exists.1 n
      obtain ⟨j', t', x', th', H', c', a', ps', er, ec', rd', e₁⟩ := h.pads.named _ _ u
      rw [u, e₁, ev, h.masked hG A a ps rd ec good a' ps' er ec' rd']
    · exact lookup_at
  obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := h
  refine ⟨{ st with }, { sl with }, { rc with }, { tg with }, { ph with }, { rn with },
    { pd with record := fun v' k f u => ?_, uses := fun y my => ?_, named := fun rid v' u => ?_ }, pr⟩
  · obtain ⟨v₀, t, x, th, H, a, ts, m, Y, b, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := pd.record v' k f u
    exact ⟨v₀, t, x, th, H, a, ts, m, Y, b, p₁, p₂, p₃, p₄, p₅, p₆, .tail _ p₇, p₈⟩
  · rcases List.mem_cons.1 my with rfl | my
    exacts [.inl ⟨_, _, rfl, r⟩, pd.uses y my]
  · unfold Mid.deposited at u; dsimp only at u; split_ifs at u with n
    · exact pd.named rid v' u
    by_cases c : rid = x.rid
    · subst c; cases lookup_at.symm.trans u; exact ⟨j, t, x, th, _, _, a, ps, rfl, ec, rd, ev⟩
    · exact pd.named rid v' ((lookup_ne c).symm.trans u)
/-- No phase of the session has opened at a party whose line still waits in the batch. -/
theorem Inv.unopened (h : w.Inv m) (A : Apart w.s.seen) {rid n} (top : ∀ v' t' x' H', w.B.Gave .view v' i → w.At i t' x' v' H' → x'.rid = rid → H'.length + 1 ≤ n)
    (short : n ≤ lockAt t + 2) {nonces} (r : (.inl (.rid t nonces), rid) ∈ w.s.seen) {k v₀ t' c ts msg} (o : w.Opened k v₀ i) (a : w.At i t' x th H)
    (q : (.inl (.opening th k ts msg), v₀) ∈ w.s.seen) (ea : ((w.A t' x H).2.phases 0).map (armed w.g w.K t' i x.rid) = some c) (er : x.rid = rid) : False := by
  have bg := began_from h.tags h.pads A o a q ea
  obtain ⟨_, -, r', -⟩ := a.2.2.2.named
  cases Heard.Apart.eq A r (er ▸ r')
  have := top _ _ _ _ bg.2.2.2.2.2.2.1 a er
  have := (ready_cases a.admits bg.2.2.2.2.2.1).1
  omega
/-- Party i seals on th, for the first time or again. -/
theorem Inv.sealed (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : Apart w.s.seen) {r} {f : Formed G} (a : w.At i t x th ((r, f.2) :: H))
    (ps : w.Passed i t x th ((r, f.2) :: H)) (kn : w.Known t x) (sn : w.Says t x ((r, f.2) :: H)) (mem : i ∈ taggers t (H.length + 2)) (ag : w.Aged i x.rid (H.length + 2))
    (ft : f.1.t = t) (fx : f.1.sown i = x) (fv : f.1.th = th) (fp : f.1.past = ((r, f.2) :: H).map (·.1)) (sh : Shade (w.A t x ((r, f.2) :: H)).2 f.1.memory)
    (top : w.Line i x.rid → ¬ w.B.Gave .failed x.rid i ∧ ∀ v' t' x' H', w.B.Gave .view v' i → w.At i t' x' v' H' → x'.rid = x.rid → H'.length ≤ H.length)
    (good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid) {la : Bool} (fl : decide (¬ f.1.live ∨ OnBytes.ready f.1.memory) = la) {z}
    (ez : does w.g true true true i (.close .view th (taggers t (H.length + 2)) la (bytesAt D w.g w.K w.S.recs t x ((r, f.2) :: H) th))
      { w.s with made := madeBy D i th 0 (w.A t x ((r, f.2) :: H)) ++ w.s.made } = z) :
    ∃ B z' u, B.desk = w.B.desk ∧ B.log = w.B.log ∧ B.spoke = w.B.spoke ∧ (∀ c, c.1 ≠ th → B.said.lookup c = w.B.said.lookup c) ∧
      (∀ d l, acts w.g (OnBytes.sealing i f) (shell w.B d l) (w.z, w.u) = .pure ((.sealed z.1, shell B d l), z', u)) ∧
      Inv { w with s := z.2, B := B, z := z', u := u } m ∧ z.2.Gave .view th i ∧ z.2.keys = w.K ∧ z.2.seen = w.s.seen := by
  have ag₀ : w.s.Agrees .view th (taggers t (H.length + 2)) := (h.agrees A a).1 nofun
  rw [does_close, if_neg fun u => u.2 (by exact ag₀)] at ez
  by_cases again : w.B.Gave .view th i
  · obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 again
    obtain ⟨t₁, x₁, r₁, H₁, a₂, -, -, -, -, -, -, -, -, -, -, -, se, -⟩ := h.records.view _ _ f₁ e₄
    obtain ⟨rfl, rfl, eH⟩ := At.same A a a₂
    rw [← eH] at se
    have I := h.remade (new := madeBy D i th 0 (w.A t x ((r, f.2) :: H))) fun ⟨_, k, _, _⟩ mc => by
      obtain ⟨rfl, rfl, ec, rfl⟩ := (made_iff' a sn).1 mc
      exact h.tags.given _ _ _ _ _ a again ec k
    let w₁ : Both D := { w with s := { w.s with made := madeBy D i th 0 (w.A t x ((r, f.2) :: H)) ++ w.s.made } }
    have g₁ : w₁.s.Gave .view th i := (h.seals.gave ..).2 again
    have cl (y) : w₁.s.closed w.g true i .view th (taggers t (H.length + 2)) y = w₁.s := if_pos g₁
    have z₁ : z.1 = _ := (congrArg Prod.fst ez.symm).trans (sealed_eq (w := w₁) (x := f) (i := i) (l := .view) (v := th) (S := taggers t (H.length + 2))
      (m := bytesAt D w.g w.K w.S.recs t x ((r, f.2) :: H) th) I.seals la (bytesAt D w.g w.K w.S.recs t x ((r, f.2) :: H) th))
    have z₂ : z.2 = w₁.s := (congrArg Prod.snd ez.symm).trans (cl _)
    have dp : f.1.depth = H.length + 2 := by
      have : (w.A t x ((r, f.2) :: H)).2.batch.isSome := sn.elim (fun u => (u.stage a.admits).2.2.2.2.1) fun u => (ready_cases a.admits u).2.1
      rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
      · rw [e] at this; cases this
      · simp [Proc.depth, e, fp]
    refine ⟨w.B, w.z, w.u, rfl, rfl, rfl, fun _ _ => rfl, fun d l => ?_, z₂ ▸ I, z₂ ▸ g₁, z₂ ▸ rfl, z₂ ▸ rfl⟩
    rw [sealing_on, fv, ft, dp]
    unfold sealingOn
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := shell w.B d l) (K := w.K) h.static.shown ..)).trans ?_)
    refine (acts_neg (by exact not_not.2 again)).trans ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_))
    rw [z₁, fl, show w₁.s.closed w₁.g true i .view th (taggers t (H.length + 2)) _ = w₁.s from cl _, show marks (shell w.B d l) w.g w.K i .view th (taggers t (H.length + 2)) f = shell w.B d l from if_pos again,
      show marks w₁.B w₁.g w₁.K i .view th (taggers t (H.length + 2)) f = w₁.B from if_pos again, show (shell w.B d l).sent.lookup (th, i) = _ from se]
    rfl
  · obtain ⟨B, z', u, eB, eL, sa, T, I⟩ := h.sealing hG sd A ⟨a, ps, kn, sn, mem, ag, ft, fx, fv, fp, sh, again, top, good⟩
    rw [fl] at T
    have z₁ : z.1 = (w.tagged' i t x th r H f).s.sealedAt w.g true i .view th (taggers t (H.length + 2)) la (bytesAt D w.g w.K w.S.recs t x ((r, f.2) :: H) th) :=
      congrArg Prod.fst ez.symm
    have z₂ : z.2 = (w.tagged' i t x th r H f).s := congrArg Prod.snd ez.symm
    exact ⟨B, z', u, eB, eL.1, eL.2, sa, fun d l => by rw [z₁]; exact T d l, z₂ ▸ I, z₂ ▸ closed_gave.2 (.inl rfl), z₂ ▸ closed_keys _, z₂ ▸ closed_seen _⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
