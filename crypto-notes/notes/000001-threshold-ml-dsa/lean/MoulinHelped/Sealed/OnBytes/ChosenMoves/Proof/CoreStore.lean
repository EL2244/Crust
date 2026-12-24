import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreStoreC
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTip
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinHelped.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne mem_honest Heard')
namespace Both
/-- Each party that stores writes the same public part on this reply. -/
theorem Primed.writes {u e y k o' H' root p} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) (po : w.Primed k o' u H' e.1 root p) (et : o'.t = o.t)
    (er : o'.x.rid = o.x.rid) (ec : H'.map (·.1) = H.map (·.1)) (mk : k ∈ storers o.t) (v') : ∃ x, w.wrote o' ((e.1, 0, v') :: H') = some (y.1, x) := by
  have kb := wrote_kind wr; have kb' : ¬ isBatch o'.t := et ▸ kb
  rw [Both.wrote, wrote_key kb']
  refine wrote_all kb tk.1.2.2.1 tk.1.mem et er (po.at'.1 ▸ mk) ec ((wrote_key kb).symm.trans wr) ((goes_iff kb').1 po.sent) ?_
  have := po.entry k
  rw [Both.msg, msgAt, run_key kb'] at this
  exact po.at'.1 ▸ this
theorem wrote_gist {k u r y} (a : w.At k o u H) (wr : w.wrote o ((r, 0, 0) :: H) = some y) : w.wrote o ((pared o.t (H.length + 2) r, 0, 0) :: gist o.t H) = some y := by
  have kb := wrote_kind wr
  rw [← gist_bare]
  exact (((goes_iff (W := W) kb).2 (key_wrote kb a.2.2.1 a.mem ((wrote_key kb).symm.trans wr)).1).gist a.2.2.1 a.mem).2.2.1.trans wr
/-- From depth 3 on, and in a batch, an open message means that all messages on its hash are open. -/
theorem Inv.all_open (h : w.Inv m) (A : w.s.Good) (a : w.At i o v H) (ne : H ≠ []) (deep : isBatch o.t ∨ 2 ≤ H.length) (op : w.Open i o v H) :
    ∀ k ∈ tagging o.t (H.length + 1) \ G.corrupt, ∃ o' H', w.At k o' v H' ∧ w.Open k o' v H' ∧ w.Says o' H' ∧ o'.ring i = o.ring k := fun k mk =>
  let ⟨o', H', p₁, p₂, p₃, p₄, _⟩ := h.all_said A a ne deep op k mk; ⟨o', H', p₁, p₂, p₃, p₄⟩
/-- A run makes its key, or an honest old party holds the key that it moves. -/
theorem Inv.source (hG : G.Ok) (h : w.Inv m) (A : w.s.Good) {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) :
    y.1.keyNo = y.1.runNo ∨ ∃ z ∈ w.z.2.stored, z.2.1.keyNo = y.1.keyNo ∧ z.2.1.rho = y.1.rho ∧ z.2.1.t = y.1.t := by
  obtain ⟨kb, len, -, no, -⟩ := tk.facts wr
  have wk := (wrote_key kb).symm.trans wr
  have nk := (key_wrote kb tk.1.2.2.1 tk.1.mem wk).2.2.2.2.2.2.2.1
  have kp := key_kept kb tk.1.2.2.1 tk.1.mem wk
  rcases ek : keyIn o.t with _ | key
  · rw [ek] at nk; exact .inl (nk.trans no.symm)
  rw [ek] at nk kp
  have lw := lock_write o.t
  obtain ⟨v', H', a', -, l', op'⟩ := h.below A.1 (n := 2) (by omega) (H.length - 2) tk.1 (by omega) tk.2.2.2.1
  obtain ⟨j, mj⟩ := honest_old hG tk.1.2.2.1
  obtain ⟨mp, hj⟩ := mem_sdiff.1 mj
  obtain ⟨o', H₁, a₁, -⟩ := h.all_said A a' (fun c => by rw [c] at l'; cases l') (.inr l'.ge) op' j
    (mem_sdiff.2 ⟨by rw [tagging_early kb (by omega)]; exact mem_union_left _ mp, hj⟩)
  have et := (a₁.across A.1 a').1
  obtain ⟨κ₀, hd, -⟩ := a₁.2.2.2.2.1
  have com : o.t.committee = key.committee := by
    revert ek; cases o.t <;> intro ek <;> cases ek <;> rfl
  obtain ⟨_, mz, -⟩ := heldIn_mem hd (et ▸ mp) (et ▸ ek)
  obtain ⟨x, mx⟩ := (h.stores.game j hj _ mz).1 j (mem_sdiff.2 ⟨com ▸ tk.1.2.2.1.1 mp, hj⟩)
  exact .inr ⟨_, mx, nk.symm, (kp key rfl).1.symm, (kp key rfl).2.symm⟩
/-- Rule 4: at a write all honest parties that store take the reply in the game, once. -/
theorem Inv.storing (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : w.s.Good) {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) :
    ∃ stored σ, o.x.rid ∈ stored ∧ (∀ d l (a : Proc G), a.rid = o.x.rid → a.past.headD {} = e.1 → a.t = o.t → a.depth = H.length + 2 →
      acts w.g (storing a y.1) (cased w.B d l w.B.pads) w.σ = .pure ((⟨⟩, { cased w.B d l w.B.pads with stored := stored }), σ)) ∧
    Inv { w with B := { w.B with stored := stored }, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 } m := by
  by_cases st : o.x.rid ∈ w.B.stored
  · exact ⟨_, w.σ, st, fun d l a e₁ _ _ _ => (acts_then _ (acts_get ..)).trans ((congrArg (acts w.g · _ _) (if_neg (not_not.2 (e₁ ▸ st)))).trans (acts_pure ..)), h⟩
  obtain ⟨kb, len, mi, no, ms⟩ := tk.facts wr
  obtain ⟨root, rt, all⟩ := h.ends A tk wr
  have lw := lock_write o.t
  let L := honest (storers o.t)
  let r := pared o.t (H.length + 2) e.1
  have mem (j) : j ∈ L ↔ j ∈ storers o.t \ G.corrupt := mem_honest.trans mem_sdiff.symm
  have : ∀ j, ∃ (o' : Origin G) (H' : Path G) (p : Base G) (c : ℕ) (x : Vals), j ∈ L → o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ H'.map (·.1) = H.map (·.1) ∧
      w.Primed j o' u H' e.1 root p ∧ p.load = some c ∧ w.wrote o' ((r, 0, 0) :: gist o'.t H') = some (y.1, x) ∧
      Copy w.z (firstOf root o.x.rid) p (w.A o' (gist o'.t H')).2 := fun j => by
    by_cases mj : j ∈ L
    swap; · exact ⟨o, H, ⟨0, false, none, false, none, 0⟩, 0, 0, fun u => (mj u).elim⟩
    obtain ⟨o', H', p, et, er, ec, -, po⟩ := all j ((mem j).1 mj)
    have mr := po.runs
    rw [if_neg fun u => st (er ▸ u), er] at mr
    have ln : H'.length = H.length := by simpa using congrArg List.length ec
    obtain ⟨c, ld⟩ := copy_load mr (last_stage' po.at' (et ▸ kb) (po.sent.gist po.at'.2.2.1 po.at'.mem).1 (by rw [gist_length, et, ln, len])).2.2.1
    obtain ⟨x, wx⟩ := po.writes tk wr et er ec (mem_sdiff.1 ((mem j).1 mj)).1 0
    replace wx := wrote_gist po.at' wx
    exact ⟨o', H', p, c, x, fun _ => ⟨et, er, ec, po, ld, by rwa [ln, show pared o'.t _ _ = r by rw [et]] at wx, mr⟩⟩
  choose O P B c x hO using this
  have ln {j} (u : j ∈ L) : (P j).length + 2 = writeK o.t := by rw [← len]; simpa using congrArg List.length (hO j u).2.2.1
  have nd : L.Nodup := Finset.sort_nodup ..
  have nd' : (L.map c).Nodup := nd.map_on fun j mj k mk ec => by
    obtain ⟨-, e₁, -, po, ld, -⟩ := hO j mj; obtain ⟨-, e₂, -, po', ld', -⟩ := hO k mk
    exact (Prod.mk.inj ((h.phases.loads _ _ _ po'.base ld').2.2 _ _ po.base (ec ▸ ld))).2
  have loop := write_loop (W := W) (r := r) (K := w.K) (root := root) (rid := o.x.rid) (v := 0) (key := y.1) (u := w.u) (used := w.used)
    hG sd O (fun j => gist (O j).t (P j)) B c x L nd' (fun j mj => let ⟨_, e₂, _, po, ld, wx, _⟩ := hO j mj
      ⟨po.at'.1, e₂, ⟨po.at'.2.2.1, po.at'.mem, by rw [po.at'.1]; exact po.at'.2.1⟩, ld, (po.sent.gist po.at'.2.2.1 po.at'.mem).1, wx⟩) w.d w.z h.static.tidy fun j mj => ⟨(hO j mj).2.2.2.2.2.2, fun z' t₁ t₂ y₀ my => by
      obtain ⟨et, er, ec, po, -⟩ := hO j mj
      have kb' : ¬ isBatch (O j).t := et ▸ kb
      obtain ⟨g₁, -, -, -, g₅⟩ := po.sent.gist po.at'.2.2.1 po.at'.mem
      obtain ⟨-, -, -, -, y₁, m₁, rfl⟩ := last_stage po.at' kb' po.sent (et ▸ ln mj)
      cases (show lastOf _ 0 = some y₀ from my).symm.trans (g₅.trans m₁)
      refine ⟨fun _ => (pared_list (mem_sdiff.1 ((mem j).1 mj)).1).trans (po.entry j), fun k mk hk => ?_⟩
      obtain ⟨o', H', p, et', er', ec', -, po'⟩ := all k (mem_sdiff.2 ⟨et ▸ (mem_erase.1 mk).2, hk⟩)
      have kb'' : ¬ isBatch o'.t := et' ▸ kb
      have l' : H'.length + 2 = writeK o'.t := by rw [et', ← len]; simpa using congrArg List.length ec'
      refine ⟨w.msg o' H', ?_, (po'.entry j).symm.trans (pared_list (et ▸ (mem_erase.1 mk).2)).symm⟩
      have g₁' := (po'.sent.gist po'.at'.2.2.1 po'.at'.mem).1
      have tg : tagAt z' (firstOf root o.x.rid) (w.A o' (gist o'.t H')).2 k (w.msg o' H') := by
        have := po'.tag; rw [er'] at this
        unfold Core.tagAt OnBytes.Core.tagAt at this ⊢
        split at this
        exacts [t₂ this, t₁ this, this]
      refine OnBytes.Core.tagAt.across tg ?_ (iff_of_true (last_stage' po'.at' kb'' g₁' (by rwa [gist_length])).2.2.1
        (last_stage' po.at' kb' g₁ (by rw [gist_length, et]; exact ln mj)).2.2.1)
      rw [Both.A, run_key kb'', run_key kb']
      exact (key_script kb' po.at'.2.2.1 po.at'.mem (et'.trans et.symm) (et.symm ▸ et' ▸ po'.at'.mem) (by rw [et', et]; exact gist_commons (ec'.trans ec.symm))
        ((goes_iff kb').1 g₁) ((goes_iff kb'').1 g₁')).1⟩
  obtain ⟨d', z', run, td, sids, wz, mi'⟩ := loop
  refine ⟨o.x.rid :: w.B.stored, (d', z', w.u, w.used), .head _, fun d l a e₁ e₂ e₃ e₄ => ?_,
    h.written (r := r) (u := u) (v' := 0) A nd kb mem st rt no (h.source hG A tk wr) td sids wz (fun n u => ?_) (fun j mj => ?_) fun l ml => ?_⟩
  · unfold ChosenMoves.storing
    refine (acts_then _ (acts_get ..)).trans ((congrArg (acts w.g · _ _) (if_pos (e₁ ▸ st))).trans ?_)
    rw [ms, e₁, e₂, e₃, e₄]
    refine (acts_then _ (run _ _ fun j mj σ y σ' u => ?_)).trans (acts_modify ..)
    obtain ⟨-, e₅, -, po, ld, -⟩ := hO j mj
    refine (acts_then _ (acts_get ..)).trans ?_
    rw [show List.lookup (o.x.rid, j) (cased w.B d l w.B.pads).base = some (B j) from e₅ ▸ po.base, Option.bind_some, ld]
    exact (acts_then _ (acts_lift _ u)).trans (acts_pure ..)
  · obtain ⟨j, mj, rfl⟩ := List.mem_map.1 u
    obtain ⟨-, e₂, -, po, ld, -⟩ := hO j mj; exact ⟨j, mj, B j, e₂ ▸ po.base, ld⟩
  · obtain ⟨e₁, e₂, -, po, -, wx, -⟩ := hO j mj; 
    exact ⟨O j, P j, B j, e₁, e₂, ln mj, by have := po.pare (d := H.length + 2) (e₁ ▸ (mem_sdiff.1 ((mem j).1 mj)).1); rwa [e₁] at this, wx, mi' j mj⟩
  · obtain ⟨o', H', p, -, -, -, -, po⟩ := all l ml; exact ⟨_, po.spoke, fun k => (pared_list (mem_sdiff.1 ml).1).trans (po.entry k)⟩
/-- The part on stored shares after the step that writes: the log, the hashes and the desks of i have grown, with one more record. -/
theorem Inv.recorded (hG : G.Ok) (h : w.Inv m) {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) (st : o.x.rid ∈ w.B.stored)
    {w' : Both W} (A : w.s.Good) (same : w'.g = w.g ∧ w'.K = w.K ∧ w'.z = w.z ∧ w'.B.stored = w.B.stored ∧ w'.B.roots = w.B.roots)
    (ats : ∀ j o v H, w.At j o v H → w'.At j o v H) (opens : ∀ j o v H, w.Open j o v H → w'.Open j o v H) (passes : ∀ j o H, w.Passed j o H → w'.Passed j o H)
    (new : w'.At i o e.2.2 (e :: H) ∧ w'.Passed i o (e :: H)) {run x said} (log : w'.S.log = w.S.log.add (.step i run x said [])) (key : said.stored = some y.1)
    (others₀ : ∀ j ≠ i, (w'.S.desk j).named = (w.S.desk j).named ∧ (w'.B.desk j).named = (w.B.desk j).named) {share'}
    (mine₀ : let κ : Ring G := ⟨fun j => if j ∈ G.members y.1.committee then o.ring j else none, ∅⟩
      (w'.S.desk i).named = (w.S.desk i).named ++ [(List.ofFn e.2.2, y.1, y.2, κ)] ∧
        (w'.B.desk i).named = (w.B.desk i).named ++ [(List.ofFn e.2.2, y.1, share', κ)]) : w'.Stores := by
  have others (j) (c : j ≠ i) : (w'.S.desk j).records = (w.S.desk j).records ∧ True := ⟨by rw [Desk.records, (others₀ j c).1]; rfl, trivial⟩
  have mine : (w'.S.desk i).records = (w.S.desk i).records ++ [(y.1, y.2, ⟨fun j => if j ∈ G.members y.1.committee then o.ring j else none, ∅⟩)] ∧ True :=
    ⟨by rw [Desk.records, mine₀.1, List.map_append]; rfl, trivial⟩
  have split₀ {j z} (u : z ∈ (w'.S.desk j).named) : z ∈ (w.S.desk j).named ∨
      j = i ∧ z = (List.ofFn e.2.2, y.1, y.2, ⟨fun j => if j ∈ G.members y.1.committee then o.ring j else none, ∅⟩) := by
    by_cases c : j = i
    · subst c; rw [mine₀.1] at u; exact (List.mem_append.1 u).imp_right fun u => ⟨rfl, List.mem_singleton.1 u⟩
    · exact .inl ((others₀ j c).1 ▸ u)
  obtain ⟨eg, eK, ez, es, er⟩ := same
  have sub := A
  obtain ⟨kb, len, mi, no, ms⟩ := tk.facts wr
  obtain ⟨root, rt, all⟩ := h.ends sub tk wr
  have so := h.stores
  have hi := tk.1.2.1
  have wr' {o H} : w'.wrote o H = w.wrote o H := by rw [Both.wrote, eg, eK]
  have sn' {o H} : w'.Sent o H ↔ w.Sent o H := by rw [Both.Sent, eg, eK]
  have split {j z} (u : z ∈ (w'.S.desk j).records) : z ∈ (w.S.desk j).records ∨
      j = i ∧ z = (y.1, y.2, ⟨fun j => if j ∈ G.members y.1.committee then o.ring j else none, ∅⟩) := by
    by_cases c : j = i
    · subst c; rw [mine.1] at u; exact (List.mem_append.1 u).imp_right fun u => ⟨rfl, List.mem_singleton.1 u⟩
    · exact .inl ((others j c).1 ▸ u)
  have keep {j z} (u : z ∈ (w.S.desk j).records) : z ∈ (w'.S.desk j).records := by
    by_cases c : j = i
    · subst c; rw [mine.1]; exact List.mem_append_left _ u
    · exact (others j c).1 ▸ u
  have game (k) (mk : k ∈ storers o.t \ G.corrupt) : ∃ x, (k, y.1, x) ∈ w.z.2.stored ∧ (k = i → x = y.2) := by
    obtain ⟨mk, hk⟩ := mem_sdiff.1 mk
    obtain ⟨o', H', p, et, er', ec, -, po⟩ := all k (mem_sdiff.2 ⟨mk, hk⟩)
    have kb' : ¬ isBatch o'.t := et ▸ kb
    have mr := po.runs
    rw [if_pos (er' ▸ st)] at mr
    obtain ⟨r', v', y', w₁, s₁, en, -⟩ := mr
    have ent (l) (ml : l ∈ storers o'.t \ G.corrupt) : e.1.list l = r'.list l := by
      obtain ⟨b, sb, eb⟩ := en l ml
      obtain ⟨_, _, _, -, -, -, -, po'⟩ := all l (et ▸ ml)
      cases sb.symm.trans po'.spoke
      exact (po'.entry k).trans eb.symm
    obtain ⟨x, wx⟩ := po.writes tk wr et er' ec mk 0
    cases wrote_one kb' po.at'.2.2.1 po.at'.mem hG ((wrote_key kb').symm.trans (wrote_gist po.at' wx)) ((wrote_key kb').symm.trans w₁)
      fun l ml => (pared_list (mem_sdiff.1 ml).1).trans (ent l ml)
    refine ⟨x, s₁, fun c => ?_⟩
    subst c
    obtain ⟨rfl, rfl⟩ := tk.1.same sub.1 h.static.seen po.at'
    exact congrArg Prod.snd (wrote_one kb' po.at'.2.2.1 po.at'.mem hG ((wrote_key kb').symm.trans wx) ((wrote_key kb').symm.trans wr) fun _ _ => rfl)
  have ring {k z} (hk : k ∉ G.corrupt) (u : z ∈ (w.S.desk k).records) (e₁ : z.1 = y.1) :
      z.2.2 i = if k ∈ G.members y.1.committee then o.ring k else none := by
    obtain ⟨z₀, m₀, rfl⟩ := List.mem_map.1 (show z ∈ (w.S.desk k).named.map (·.2) from u)
    obtain ⟨-, o₁, v₁, H₁, a₁, ps, w₁, eκ, -⟩ := so.made k hk z₀ m₀
    have kb₁ := wrote_kind w₁
    obtain ⟨-, l₁, mk, -, -, n₁, -⟩ := key_wrote kb₁ a₁.2.2.1 a₁.mem ((wrote_key kb₁).symm.trans w₁)
    have rid : o₁.x.rid = o.x.rid := code_inj (n₁.symm.trans (e₁ ▸ no))
    have et := (a₁.rid sub.1 tk.1 rid).1
    rw [a₁.1, et] at mk
    obtain ⟨o', H', p, -, er', -, rg, po⟩ := all k (mem_sdiff.2 ⟨mk, hk⟩)
    have lw := lock_write o₁.t
    obtain ⟨e₀, H₀, rfl⟩ := List.exists_cons_of_length_pos (l := H₁) (by omega)
    obtain ⟨-, -, s₀, op, -⟩ := ps e₀ H₀ rfl
    obtain ⟨-, rfl⟩ := po.top _ o₁ H₀ a₁.tail.1 (rid.trans er'.symm) (fun c => by rw [c] at l₁; simp at l₁; omega) op
      (last_stage a₁.tail.1 kb₁ s₀ l₁).1
    rw [eκ, e₁, ms]; simp only [if_pos mi, if_pos mk, rg]
  refine ⟨fun j => ?_, fun j hj z u => ?_, fun k u => ?_, fun j hj z u => ?_, fun j hj k hk z u z' u' e₁ n => ?_, ez ▸ es ▸ so.once, fun rid u => ?_⟩
  · by_cases c : j = i
    · subst c; rw [mine₀.1, mine₀.2, List.map_append, List.map_append, so.shadow]; rfl
    · rw [(others₀ j c).1, (others₀ j c).2, so.shadow]
  · rcases split₀ u with u | ⟨rfl, rfl⟩
    · obtain ⟨⟨a, b, c, d, n, p₁, p₂⟩, o₁, v₁, H₁, p₃, p₄, p₅, p₆, p₇⟩ := so.made j hj z u
      exact ⟨⟨a, b, c, d, n, log ▸ .tail _ p₁, p₂⟩, o₁, v₁, H₁, ats _ _ _ _ p₃, passes _ _ _ p₄, wr'.trans p₅, p₆, es ▸ p₇.1, p₇.2⟩
    · exact ⟨⟨_, run, x, said, [], by rw [log]; exact .head _, key⟩, o, _, _, new.1, new.2, wr'.trans wr, rfl, es ▸ st, rfl⟩
  · obtain ⟨a, b, c, d, n, p₁, p₂⟩ := u
    rw [log] at p₁
    rcases List.mem_cons.1 p₁ with p₁ | p₁
    · cases p₁; exact ⟨_, hi, _, mine.1 ▸ List.mem_append_right _ (.head _), Option.some.inj (key.symm.trans p₂)⟩
    · obtain ⟨j, hj, z, u, e₁⟩ := so.logged k ⟨a, b, c, d, n, p₁, p₂⟩; exact ⟨j, hj, z, keep u, e₁⟩
  · rw [ez]
    rcases split u with u | ⟨rfl, rfl⟩
    · exact so.game j hj z u
    · obtain ⟨x, s₁, s₂⟩ := game j (mem_sdiff.2 ⟨mi, hi⟩)
      exact ⟨fun k mk => (game k (ms ▸ mk)).imp fun _ u => u.1, fun x' u => ((so.once _ s₁).2.1 x' u).trans (s₂ rfl)⟩
  · rcases split u with u | ⟨rfl, rfl⟩ <;> rcases split u' with u' | ⟨rfl, rfl⟩
    exacts [so.rings j hj k hk z u z' u' e₁ n, ring hj u e₁, (ring hk u' e₁.symm).symm, (n rfl).elim]
  · obtain ⟨t, root', p₁, p₂, p₃⟩ := so.began rid (es ▸ u)
    exact ⟨t, root', er ▸ p₁, p₂, fun j mj => let ⟨o₁, v₁, H₁, q₁, q₂, q₃, q₄, q₅⟩ := p₃ j mj; ⟨o₁, v₁, H₁, ats _ _ _ _ q₁, q₂, opens _ _ _ _ q₃, sn'.2 q₄, q₅⟩⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
