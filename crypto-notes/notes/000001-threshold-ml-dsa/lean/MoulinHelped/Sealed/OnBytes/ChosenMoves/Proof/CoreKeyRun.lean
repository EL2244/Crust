import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreKeyRunB
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Passes' echoIn madeBy scriptOf lockAt sendP eval_send eval_hear took_clear took_stop clears_late clears_early sent_tags next_party)

/-! ## The steps after the commit point -/
section Finish
variable {t : Task G} {i : Party G} {K K' : KeyInfo → Prop} {ω : Oracles} {n : ℕ} {b : α} {p : PostCommit G α}
theorem stores_imp (h : Writing t K b n p) (u : ∀ k, K k → K' k) : Writing t K' b n p := by
  induction p generalizing n with
  | done => exact h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact h.imp (fun v => ⟨v.1, fun y => ih y (v.2 y)⟩) fun ⟨e, key, share, v, w⟩ => ⟨e, key, share, u _ v, w⟩
theorem stores_stow (h : Writing t K b n p) (own) : stow ω own p = (.fail, none) ∨ (∃ s k, stow ω own p = (.send s k, none) ∧ Writing t K b n (.send s k)) ∨
    n = writeK t ∧ ∃ key x, K key ∧ stow ω own p = (.send { echo := storers t } fun _ _ => .ask (.report key) fun _ => .done b, some (key, x)) := by
  induction p with
  | done => exact h.elim
  | fail => exact .inl rfl
  | send m k => exact .inr (.inl ⟨m, k, rfl, h⟩)
  | ask x k ih =>
    rcases h with ⟨q, h⟩ | ⟨e, key, share, v, w⟩
    · rw [stow_ask _ fun _ _ e => by subst e; exact q]; exact ih _ (h _)
    · exact .inr (.inr ⟨e, key, _, v, by rw [w, stow_store]; rfl⟩)
/-- The public part of a share that a run stores. -/
def Fits (t : Task G) (rid : Dig) (k : KeyInfo) : Prop := k.runNo = code rid ∧ G.members k.committee = storers t ∧ k.keyNo = (keyIn t).elim (code rid) (·.keyNo) ∧
  ∀ k₀ ∈ keyIn t, k.rho = k₀.rho ∧ k.t = k₀.t
theorem stores_finish (kb : ¬ isBatch t) (mem : i ∈ everyone t) (rid) : Writing t (Fits t rid) none (lockK t + 1) (finish i t rid) := by
  cases t with
  | batch => exact (kb rfl).elim
  | keygen ρ => exact (stores_imp (K' := Fits (.keygen ρ) rid) (stores_keygen (everyone_keygen ρ ▸ mem) rid _ _) fun k u => ⟨u.1, by rw [u.2.2]; rfl, u.2.1, fun _ e => by cases e⟩).map fun _ => none
  | reshare => exact (stores_imp (K' := Fits _ rid) (stores_reshare (code rid)) fun k u => by subst u; exact ⟨rfl, rfl, rfl, fun _ e => by cases Option.some.inj e; exact ⟨rfl, rfl⟩⟩).map fun _ => none
/-- A message that opens nothing to test: no echo, no list and no seed. -/
def Bare (s : Outgoing G OutputShares) : Prop := s.echo = ∅ ∧ s.lists = false ∧ s.spread = false ∧ ∀ o c, (s.body o).seeds c = none
theorem leaves_finish (d : Departs i t) (rid) : lockK t = 2 ∧ writeK t = 8 ∧ ∃ s k, finish i t rid = .send s k ∧ Bare s := by
  cases t with
  | reshare S key ρ =>
    obtain ⟨b, e⟩ := leaves_reshare (S := S) (key := key) (show i ∉ G.members ρ from d.2) (code rid)
    exact ⟨rfl, rfl, _, _, by rw [finish, e]; rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | _ => cases d.1
theorem old_numbers (d : Departs i t) : lockK t = 2 ∧ writeK t = 8 := let ⟨a, b, _⟩ := leaves_finish d 0; ⟨a, b⟩
theorem lock_lt (t : Task G) : 2 ≤ lockK t ∧ lockK t + 5 < writeK t := by cases t <;> simp [lockK, writeK]
end Finish

/-! ## The true states of a key run -/
variable {g : Fix G} {o o' : Origin G} {σ σ' : Streams G} {H H' : Path G}
def Goes (g : Fix G) (o : Origin G) (σ : Streams G) (H : Path G) : Prop := ∃ b, (keyRun g o σ H).1.1 = .sent b
/-- The wide integers that the reply e makes a party draw. -/
def wideAt (g : Fix G) (o : Origin G) (m : Memory G) (v : Dig) : Vals :=
  if o.t matches .keygen _ ∧ commits m then wideOf (extraAt g (.wide o.x.i o.x.s v)) else 0
theorem key_cons {e} (s : Goes g o σ H) : keyRun g o σ (e :: H) = Hop.eval (answers (ora g) σ (fun _ _ => 0) fun _ _ _ => true)
    (replied o.x.i o.t (keyRun g o σ H).2.1 o.share o.x.rid (wideAt g o (keyRun g o σ H).2.1 e.2.2) e.1 e.2.1 0) :=
  if_neg fun u => let ⟨b, v⟩ := s; u b v
theorem key_dead {e} (n : ¬ Goes g o σ H) : keyRun g o σ (e :: H) = ((.quiet, 0), {}, none) := if_pos fun b v => n ⟨b, v⟩
theorem Goes.tail {e} (s : Goes g o σ (e :: H)) : Goes g o σ H := by_contra fun n => by
  obtain ⟨b, s⟩ := s
  rw [key_dead n] at s; cases s
theorem key_nil (e : o'.x.i = o.x.i) (e' : o'.t = o.t) : keyRun g o' σ [] = keyRun g o σ [] := by simp only [keyRun, e, e']
theorem key_owned : Owned o.x.i (keyRun g o σ H).2.1 := by
  induction H with
  | nil => simp only [keyRun, dealt_form]; exact ⟨fun _ v => by cases v; exact next_party .., nofun, nofun⟩
  | cons e H ih =>
    by_cases s : Goes g o σ H
    · rw [key_cons s]; exact owned_replied ih
    · rw [key_dead s]; exact ⟨nofun, nofun, fun _ _ => rfl⟩
/-- The steps make no batch ready. -/
def Poolless : PostCommit G (Option ReadyBatch) → Prop
  | .send _ k => ∀ r l, Poolless (k r l) | .ask _ k => ∀ y, Poolless (k y) | .done b => b = none | .fail => True
theorem poolless_map (p : PostCommit G α) : Poolless ((fun _ => none) <$> p) := by
  show Poolless (p.bind fun _ => .done none)
  induction p with
  | done => rfl
  | fail => trivial
  | send s k ih => exact ih
  | ask x k ih => exact ih
theorem Poolless.stow {p : PostCommit G (Option ReadyBatch)} (h : Poolless p) (ω own) : Poolless (stow ω own p).1 := by
  induction p with
  | ask x k ih =>
    by_cases c : ∃ key share, x = .store key share
    · obtain ⟨key, share, rfl⟩ := c
      rw [stow_store]; exact ih () (h ())
    · rw [stow_ask _ fun a b e => c ⟨a, b, e⟩]; exact ih _ (h _)
  | _ => exact h
def Unpooled (m : Memory G) : Prop := ∀ c ∈ m.phases 0, c.result.join = none ∧ ∀ k ∈ c.wait, ∀ r l, Poolless (k r l)
theorem dry_onward {ω τ} {m : Memory G} {c : Phase G} {p} (w : c.wait = none) (r : c.result.join = none) (h : Poolless p) : Unpooled (onwardP ω τ m c p).2.1 := by
  have := h.stow ω c.own
  simp only [onwardP]
  generalize (stow ω c.own p).1 = q at this
  intro c' u
  simp only [update_self, Option.mem_def, Option.some.injEq] at u; subst u
  cases q with
  | send s k => exact ⟨r, fun _ u => by cases u; exact this⟩
  | done b => cases this; exact ⟨rfl, fun _ u => by simp [sendP, Sessions.next, w] at u⟩
  | _ => exact ⟨r, fun _ u => by simp [sendP, Sessions.next, w] at u⟩
theorem key_dry : Unpooled (keyRun g o σ H).2.1 := by
  induction H with
  | nil => simp only [keyRun, dealt_form]; exact nofun
  | cons e H ih =>
    by_cases s : Goes g o σ H
    swap; · rw [key_dead s]; exact nofun
    rw [key_cons s]
    generalize (keyRun g o σ H).2.1 = m at ih
    rcases p : m.phases 0 with _ | c
    · rcases b : m.batch with _ | a
      · rw [replied_none p b]; exact ih
      rw [replied_early p b]
      rcases Sessions.took _ _ _ _ with _ | y | q
      · exact ih
      · exact ih
      cases q with
      | done z =>
        dsimp only
        by_cases kb : isBatch o.t
        · rw [entered_batch kb]; exact ih
        obtain ⟨f, hf⟩ := entered_key (ω := ora g) (i := o.x.i) (rid := o.x.rid) kb z
        rw [hf]
        refine dry_onward rfl rfl ?_
        unfold finish; split; exacts [poolless_map _, poolless_map _, trivial]
      | _ => exact ih
    · rw [replied_late p]
      rcases u : Sessions.took c e.1 e.2.1 (fun _ _ => true) with _ | y | q
      · exact ih
      · exact ih
      refine dry_onward rfl (ih c p).1 ?_
      split
      · unfold lingers; split; exacts [fun _ _ => trivial, trivial]
      rcases w : c.wait with _ | k
      · simp [Sessions.took, w] at u
      rcases hd : c.log.head? with _ | ⟨s', b⟩
      · simp [Sessions.took, w, hd] at u
      rcases took_cases w hd e.1 e.2.1 (fun _ _ => true) with ⟨z, v, -⟩ | v <;> rw [v] at u <;> cases u
      exact (ih c p).2 k w _ _
/-- A key run makes no batch ready. -/
theorem key_unready : ¬ ready (keyRun g o σ H).2.1 := fun h => by
  obtain ⟨c, p, u⟩ := Option.any_eq_true _ _ |>.1 h
  rw [(key_dry c p).1] at u; cases u
/-- Before the commit point. -/
def InEarly (o : Origin G) (σ : Streams G) (H : Path G) (y : Moved G) : Prop := (∀ k, y.2.1.phases k = none) ∧ y.2.2 = none ∧ ∃ a s k, y.2.1.batch = some a ∧
  a.transcript = ⟨o.t, H.map (·.1) ++ [({} : Broadcast G)]⟩ ∧ a.wait = some k ∧ a.log.head? = some (s, s.body a.own) ∧ y.1.1 = .sent (s.body a.own) ∧
  Along (KeyEarly o.t) (fun n _ => n = lockK o.t + 1) (H.length + 1) (.send s k) ∧ a.own.streams = σ
/-- After it: before the write, at the write, or at an old party. -/
def InLate (o : Origin G) (σ : Streams G) (H : Path G) (y : Moved G) : Prop := (∀ k, y.2.1.phases (k + 1) = none) ∧ ∃ a c s k, y.2.1.batch = some a ∧
  a.transcript.task = o.t ∧ a.own.streams = σ ∧ y.2.1.phases 0 = some c ∧ c.transcript = ⟨o.t, H.map (·.1) ++ [({} : Broadcast G)]⟩ ∧ c.result = none ∧
  c.wait = some k ∧ c.log.head? = some (s, s.body c.own) ∧ y.1.1 = .sent (s.body c.own) ∧
  (y.2.2 = none ∧ Writing o.t (Fits o.t o.x.rid) none (H.length + 1) (.send s k) ∧ ¬ Departs o.x.i o.t ∨
    (H.length + 1 = writeK o.t ∧ ¬ Departs o.x.i o.t ∧ s = { echo := storers o.t } ∧
      ∃ key x, Fits o.t o.x.rid key ∧ y.2.2 = some (key, x) ∧ k = fun _ _ => .ask (.report key) fun _ => .done none) ∨
    y.2.2 = none ∧ Departs o.x.i o.t ∧ 2 ≤ H.length ∧ H.length ≤ 4 ∧ Bare s ∧ (3 ≤ H.length → s = {}))
/-- The last message after the commit point, with the steps that follow. -/
def headOf (m : Memory G) : Option (PostCommit G (Option ReadyBatch)) := (m.phases 0).bind fun c => c.wait.bind fun k => c.log.head?.map fun y => .send y.1 k
theorem onward_late {m : Memory G} {a : Batch G} {c : Phase G} {p} (ph : ∀ k, m.phases (k + 1) = none) (ba : m.batch = some a) (ta : a.transcript.task = o.t)
    (st : a.own.streams = σ) (tr : c.transcript = ⟨o.t, H.map (·.1) ++ [({} : Broadcast G)]⟩) (res : c.result = none)
    (sp : Writing o.t (Fits o.t o.x.rid) none (H.length + 1) p ∧ ¬ Departs o.x.i o.t ∨
      Departs o.x.i o.t ∧ (p = .fail ∨ ∃ s k, p = .send s k ∧ 2 ≤ H.length ∧ H.length ≤ 4 ∧ Bare s ∧ (3 ≤ H.length → s = {}))) :
    let y := onwardP (ora g) (fun _ _ => 0) m c p
    y.1.1 = .quiet ∧ y.2.2 = none ∨ InLate o σ H y ∧ headOf y.2.1 = some (stow (ora g) c.own p).1 := by
  have up {x} (k : ℕ) : update m.phases 0 x (k + 1) = none := (update_of_ne k.succ_ne_zero ..).trans (ph k)
  rcases sp with ⟨sp, nd⟩ | ⟨d, rfl | ⟨s, k, rfl, u⟩⟩
  · rcases stores_stow (ω := ora g) sp c.own with e | ⟨s, k, e, u⟩ | ⟨n, key, x, f, e⟩ <;> simp only [onwardP, e]
    · exact .inl ⟨rfl, trivial⟩
    · exact .inr ⟨⟨fun k => by dsimp only; exact up k, a, Sessions.next c c.own (.send s k), s, k, ba, ta, st, rfl, tr, res, rfl, rfl, rfl, .inl ⟨rfl, u, nd⟩⟩,
        by simp [headOf, sendP, Sessions.next]⟩
    · exact .inr ⟨⟨fun k => by dsimp only; exact up k, a, Sessions.next c c.own (.send { echo := storers o.t } fun _ _ => .ask (.report key) fun _ => .done none),
        _, _, ba, ta, st, rfl, tr, res, rfl, rfl, rfl, .inr (.inl ⟨n, nd, rfl, key, x, f, rfl, rfl⟩)⟩, by simp [headOf, sendP, Sessions.next]⟩
  · exact .inl ⟨rfl, rfl⟩
  · simp only [onwardP, stow_send]
    exact .inr ⟨⟨fun k => by dsimp only; exact up k, a, Sessions.next c c.own (.send s k), s, k, ba, ta, st, rfl, tr, res, rfl, rfl, rfl, .inr (.inr ⟨rfl, d, u⟩)⟩,
      by simp [headOf, sendP, Sessions.next]⟩
variable (kb : ¬ isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t)
include kb mem in
/-- One step from a run that has sent. -/
theorem key_step {e} (s : Goes g o σ H) (st : InEarly o σ H (keyRun g o σ H) ∨ InLate o σ H (keyRun g o σ H)) : let y := keyRun g o σ (e :: H)
    y.1.1 = .quiet ∧ y.2.2 = none ∨ InEarly o σ (e :: H) y ∨ InLate o σ (e :: H) y ∧
      ((∃ own, headOf (keyRun g o σ H).2.1 = none ∧ headOf y.2.1 = some (stow (ora g) own (finish o.x.i o.t o.x.rid)).1) ∨
        ∃ c s k, (keyRun g o σ H).2.1.phases 0 = some c ∧ headOf (keyRun g o σ H).2.1 = some (.send s k) ∧ (¬ Departs o.x.i o.t →
          let z := stow (ora g) c.own (k e.1 (if s.spread then e.2.1 false else e.1.list)); headOf y.2.1 = some z.1 ∧ y.2.2 = z.2)) := by
  obtain ⟨r, h, v⟩ := e
  simp only [key_cons s]
  generalize wideAt .. = wd
  generalize keyRun g o σ H = y at st
  rcases st with ⟨ph, -, a, s, k, ba, tr, w, hd, -, al, str⟩ | ⟨ph, a, c, s, k, ba, ta, str, p₀, tr, res, w, hd, -, al⟩
  · rw [replied_early (ph 0) ba]
    rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
    · exact .inl ⟨rfl, rfl⟩
    have al' := al.2 r (if s.spread then h false else r.list)
    generalize k r _ = p at al'
    have tr' : (earlyBy o.t a r h).transcript = ⟨o.t, (((r, h, v) :: H : Path G).map (·.1)) ++ [({} : Broadcast G)]⟩ := by simp only [earlyBy, tr]; rfl
    cases p with
    | ask z => exact z.elim
    | fail => exact .inl ⟨rfl, rfl⟩
    | send s' k' => exact .inr (.inl ⟨ph, rfl, _, s', k', rfl, tr', rfl, rfl, rfl, al', str⟩)
    | done z =>
      obtain ⟨f, hf⟩ := entered_key (ω := ora g) (i := o.x.i) (rid := o.x.rid) kb z
      have n : ((r, h, v) :: H : Path G).length + 1 = lockK o.t + 1 := al'
      dsimp only; rw [hf]
      refine (onward_late (H := (r, h, v) :: H) (m := { y.2.1 with batch := some (earlyBy o.t a r h) }) (fun k => ph _) rfl rfl str tr' rfl
        ?_).imp_right fun u => .inr ⟨u.1, .inl ⟨_, by simp [headOf, ph 0], u.2⟩⟩
      by_cases d : Departs o.x.i o.t
      · obtain ⟨l, -, s', k', e', b'⟩ := leaves_finish d o.x.rid
        exact .inr ⟨d, .inr ⟨s', k', e', by omega, by omega, b', by omega⟩⟩
      · exact .inl ⟨n ▸ stores_finish kb mem _, d⟩
  · rw [replied_late p₀]
    rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
    · exact .inl ⟨rfl, rfl⟩
    dsimp only
    rcases al with ⟨-, sp, nd⟩ | ⟨-, nd, -, key, x, -, -, rfl⟩ | ⟨-, d, lo, hi, -⟩
    · rw [if_neg nd]
      exact (onward_late (H := (r, h, v) :: H) (c := lateBy o.t c r) ph ba ta str (by simp only [lateBy, tr]; rfl) res (.inl ⟨sp.2 _ _, nd⟩)).imp_right
        fun u => .inr ⟨u.1, .inr ⟨c, s, k, p₀, by simp [headOf, p₀, w, hd], fun _ => ⟨u.2, rfl⟩⟩⟩
    · rw [if_neg nd]; exact .inl ⟨rfl, rfl⟩
    · rw [if_pos d]
      refine (onward_late (H := (r, h, v) :: H) (c := lateBy o.t c r) ph ba ta str (by simp only [lateBy, tr]; rfl) res (.inr ⟨d, ?_⟩)).imp_right
        fun u => .inr ⟨u.1, .inr ⟨c, s, k, p₀, by simp [headOf, p₀, w, hd], fun u => (u d).elim⟩⟩
      have len : c.transcript.past.length = H.length + 1 := by simp [tr]
      rw [lingers, len]; split
      · exact .inr ⟨_, _, rfl, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
      · exact .inl rfl
include kb ok mem
theorem early_nil : InEarly o σ [] (keyRun g o σ []) := by
  obtain ⟨k, e⟩ := party_deal (i := o.x.i) kb
  have e : OnBytes.Core.second o.t o.x.i = _ := e
  have al : Along (KeyEarly o.t) (fun n _ => n = lockK o.t + 1) 1 (OnBytes.Core.second o.t o.x.i) := by
    have := along_keyRun (i := o.x.i) kb ok
    unfold OnBytes.Core.second
    rcases o with ⟨t, x, _⟩
    cases t <;> first | exact (kb rfl).elim | exact this.2 {} 0
  simp only [keyRun, dealt_form, e]; rw [e] at al
  exact ⟨fun _ => rfl, rfl, _, _, k, rfl, rfl, rfl, rfl, rfl, al, rfl⟩
theorem goes_nil : Goes g o σ [] := let ⟨_, _, _, _, _, _, _, _, _, u, _⟩ := early_nil (g := g) (σ := σ) kb ok mem; ⟨_, u⟩
theorem Goes.cases (s : Goes g o σ H) : InEarly o σ H (keyRun g o σ H) ∨ InLate o σ H (keyRun g o σ H) := by
  induction H with
  | nil => exact .inl (early_nil kb ok mem)
  | cons e H ih =>
    rcases key_step kb mem s.tail (ih s.tail) with u | u | u
    · obtain ⟨b, s⟩ := s; rw [u.1] at s; cases s
    exacts [.inl u, .inr u.1]
/-- The stage follows from the depth. -/
theorem Goes.stage (s : Goes g o σ H) : let y := keyRun g o σ H; let m := y.2.1
    ((m.phases 0).isSome ↔ lockK o.t < H.length + 1) ∧ (commits m ↔ H.length + 1 = lockK o.t) ∧ H.length + 1 ≤ writeK o.t ∧ ¬ ready m ∧
    m.batch.isSome ∧ (∀ k, m.phases (k + 1) = none) ∧ ({ t := o.t, source := o.x.s, nonce := o.x.nonce, memory := m } : Proc G).waits ∧
    echoOf m ⊆ tagging o.t (H.length + 1) ∧ echoIn m 0 = echoOf m ∧ (∃ z ∈ lastOf m 0, z.2.2.2 = bodyOf y.1.1) ∧ (H = [] → echoOf m = ∅) ∧
    (y.2.2.isSome ↔ H.length + 1 = writeK o.t) ∧ (∀ c, (bodyOf y.1.1).seeds c = none) ∧ (∀ a ∈ m.batch, a.transcript.task = o.t ∧ a.own.streams = σ) ∧
    (H.length = 1 → echoOf m = everyone o.t ∧ (bodyOf y.1.1).entry = 0 ∧ ∀ z ∈ lastOf m 0, z.2.1 = false ∧ z.2.2.1 = false) ∧
    (H.length + 2 = writeK o.t → echoOf m = storers o.t ∧ ∀ z ∈ lastOf m 0, z.2.1 = true ∧ z.2.2.1 = false) ∧
    (o.x.i ∉ storers o.t → H.length + 1 < writeK o.t) := by
  have lk := lock_lt o.t
  intro y m
  rcases s.cases kb ok mem with ⟨ph, nw, a, s, k, ba, tr, w, hd, sent, al, str⟩ | ⟨ph, a, c, s, k, ba, ta, str, p, -, res, w, hd, sent, al⟩
  · have er := al.1; have le := er.le; have p := ph 0
    have ec : echoOf m = s.echo := by simp only [m, y, echoOf, p, ba, hd, Option.elim_some]
    have lo : lastOf m 0 = some (s.echo, s.lists, s.spread, s.body a.own) := by simp only [m, y, lastOf, p, ba, hd, if_true, Option.map_some]
    refine ⟨by simp only [m, y, p]; simp; omega, ?_, by omega, by simp [m, y, ready, p], by simp [m, y, ba], fun _ => ph _, by simp [m, y, Proc.waits, p, ba, w],
      ec ▸ er.echo, by rw [echoIn, lo, ec]; rfl, ⟨_, lo, by simp only [y, sent]; rfl⟩, fun e => by rw [ec]; exact (er.low (by simp [e])).1,
      by simp only [y, nw]; simp; omega, fun c => by simp only [y, sent]; exact er.seeds .., fun b u => by cases ba.symm.trans u; exact ⟨by rw [tr], str⟩,
      fun e => ?_, fun e => by omega, fun _ => by omega⟩
    · refine Iff.trans ?_ er.lock
      simp only [m, y, commits, p, ba, hd, Option.isNone_none, Option.any_some, Bool.true_and]
      cases s.step <;> rfl
    · obtain ⟨u₁, u₂, u₃⟩ := er.all (.inl (by omega))
      exact ⟨ec ▸ u₁, by simp only [y, sent]; exact u₃ _, fun z u => by cases lo.symm.trans u; exact ⟨u₂, er.flat⟩⟩
  · have ec : echoOf m = s.echo := by simp only [m, y, echoOf, p, hd, Option.elim_some]
    have lo : lastOf m 0 = some (s.echo, s.lists, s.spread, s.body c.own) := by simp only [m, y, lastOf, p, hd, Option.map_some]
    have len : lockK o.t < H.length + 1 ∧ H.length + 1 ≤ writeK o.t := by
      rcases al with ⟨-, sp, -⟩ | ⟨e, -⟩ | ⟨-, d, lo, hi, -⟩
      · have := sp.1.lt; omega
      · omega
      · have := old_numbers d; omega
    refine ⟨by simp only [m, y, p]; simp; omega, by simp [m, y, commits, p]; omega, len.2, by simp [m, y, ready, p, res], by simp [m, y, ba], ph,
      by simp [m, y, Proc.waits, p, w], ?_, by rw [echoIn, lo, ec]; rfl, ⟨_, lo, by simp only [y, sent]; rfl⟩, fun e => by subst e; simp at len; omega, ?_, fun x => ?_,
      fun b u => by cases ba.symm.trans u; exact ⟨ta, str⟩, fun e => by omega, fun e => ?_, fun u => ?_⟩
    all_goals rcases al with ⟨nw, sp, nd⟩ | ⟨n, nd, rfl, key, x', -, nw, -⟩ | ⟨nw, d, lo', hi, bare, -⟩
    · exact ec ▸ sp.1.echo
    · rw [ec, n, tagging_write kb]
    · rw [ec, bare.1]; exact empty_subset _
    · have := sp.1.lt; simp only [y, nw]; simp; omega
    · simp only [y, nw]; simpa using n
    · have := old_numbers d; simp only [y, nw]; simp; omega
    · simp only [y, sent]; exact sp.1.seeds ..
    · simp only [y, sent]; rfl
    · simp only [y, sent]; exact bare.2.2.2 ..
    · obtain ⟨u₁, u₂⟩ := sp.1.last (by omega)
      refine ⟨ec ▸ u₁, fun z u => ?_⟩
      cases lo.symm.trans u
      refine ⟨u₂, sp.1.spread.trans (decide_eq_false fun v => ?_)⟩
      rcases o with ⟨t, _⟩; cases t <;> simp_all [writeK]
    · omega
    · have := old_numbers d; omega
    · exact sp.1.lt.2
    · exact (nd ((departs_iff kb mem).2 u)).elim
    · have := old_numbers d; omega
/-- An old party sends no entry and no tag after the commit point, an empty message after round 4, and nothing after round 6. -/
theorem Goes.old (s : Goes g o σ H) (d : Departs o.x.i o.t) : let y := keyRun g o σ H
    H.length ≤ 4 ∧ y.2.2 = none ∧ (2 ≤ H.length → echoOf y.2.1 = ∅ ∧ ∀ z ∈ lastOf y.2.1 0, z.1 = ∅ ∧ z.2.1 = false ∧ z.2.2.1 = false) ∧
    (3 ≤ H.length → y.1.1 = .sent {}) := by
  have := old_numbers d
  rcases s.cases kb ok mem with ⟨ph, nw, a, s, k, ba, tr, w, hd, sent, al, str⟩ | ⟨ph, a, c, s, k, ba, ta, str, p, -, res, w, hd, sent, al⟩
  · have := al.1.le
    exact ⟨by omega, nw, fun _ => by omega, fun _ => by omega⟩
  rcases al with ⟨-, -, nd⟩ | ⟨-, nd, -⟩ | ⟨nw, -, lo, hi, bare, e⟩
  · exact (nd d).elim
  · exact (nd d).elim
  refine ⟨hi, nw, fun _ => ⟨by simp only [echoOf, p, hd, Option.elim_some, bare.1], fun z u => ?_⟩, fun u => by rw [sent, e u]⟩
  simp only [lastOf, p, hd, Option.map_some, Option.mem_def, Option.some.injEq] at u; subst u; exact ⟨bare.1, bare.2.1, bare.2.2.1⟩
/-- An old party of a resharing sends its empty messages on any reply. -/
theorem Goes.lingers {e} (s : Goes g o σ H) (d : Departs o.x.i o.t) (lo : 2 ≤ H.length) (hi : H.length < 4) : Goes g o σ (e :: H) := by
  rcases s.cases kb ok mem with ⟨-, -, a, s, k, -, -, -, -, -, al, -⟩ | ⟨ph, a, c, m, k, ba, ta, str, p, tr, res, w, hd, sent, al⟩
  · have := al.1.le; have := old_numbers d; omega
  rcases al with ⟨-, -, nd⟩ | ⟨-, nd, -⟩ | ⟨-, -, -, -, bare, -⟩
  · exact (nd d).elim
  · exact (nd d).elim
  have len : c.transcript.past.length = H.length + 1 := by simp [tr]
  refine ⟨{}, ?_⟩
  rw [key_cons s, replied_late p, took_clear fun z u => by cases hd.symm.trans u; exact ⟨fun v => by simp [bare.2.1] at v, fun _ _ => rfl⟩]
  simp only [w, hd, Option.bind_some, Option.map_some, if_pos d, ChosenMoves.lingers, len, if_pos (show H.length + 1 ≤ 4 by omega)]
  rfl
theorem Goes.head (s : Goes g o σ H) : (headOf (keyRun g o σ H).2.1).isSome ↔ lockK o.t < H.length + 1 := by
  rw [← (s.stage kb ok mem).1]
  rcases s.cases kb ok mem with ⟨ph, -⟩ | ⟨-, a, c, s, k, -, -, -, p, -, -, w, hd, -⟩
  · simp [headOf, ph 0]
  · simp [headOf, p, w, hd]
/-- On equal common parts two parties follow the same steps. -/
theorem twin_at (e₀ : o'.t = o.t) (e₁ : o'.x.rid = o.x.rid) (mem' : o'.x.i ∈ everyone o.t) (st : o.x.i ∈ storers o.t) (st' : o'.x.i ∈ storers o.t)
    (c : H'.map (·.1) = H.map (·.1)) (s : Goes g o σ H) (s' : Goes g o' σ' H') (lt : H.length + 1 < writeK o.t) :
    ∀ p ∈ headOf (keyRun g o σ H).2.1, ∀ q ∈ headOf (keyRun g o' σ' H').2.1, Twin o.t G.Ok (H.length + 1) p q := by
  have kb' : ¬ isBatch o'.t := e₀ ▸ kb; have ok' : o'.t.Ok := e₀ ▸ ok; have mem'' : o'.x.i ∈ everyone o'.t := e₀ ▸ mem'
  have nd : ¬ Departs o.x.i o.t := fun u => (departs_iff kb mem).1 u st
  have nd' : ¬ Departs o'.x.i o'.t := fun u => (departs_iff kb' mem'').1 u (e₀ ▸ st')
  induction H generalizing H' with
  | nil => intro p u; have := (s.head kb ok mem).1 (by rw [u]; rfl); have := lock_lt o.t; simp at *; omega
  | cons e H ih =>
    obtain ⟨e', H', rfl⟩ : ∃ e' H₀, H' = e' :: H₀ := by cases H' <;> simp_all
    obtain ⟨c₁, c₂⟩ := List.cons.inj c
    have len : H'.length = H.length := by simpa using congrArg List.length c₂
    have hd := s.tail.head kb ok mem; have hd' := s'.tail.head kb' ok' mem''; have hn := s.head kb ok mem
    rw [e₀, len] at hd'
    intro p u q u'
    rcases key_step (e := e) kb mem s.tail (s.tail.cases kb ok mem) with w | w | ⟨-, w⟩
    · obtain ⟨b, s⟩ := s; rw [w.1] at s; cases s
    · simp [headOf, w.1 0] at u
    rcases key_step (e := e') kb' mem'' s'.tail (s'.tail.cases kb' ok' mem'') with w' | w' | ⟨-, w'⟩
    · obtain ⟨b, s'⟩ := s'; rw [w'.1] at s'; cases s'
    · simp [headOf, w'.1 0] at u'
    rcases w with ⟨own, w₁, w₂⟩ | ⟨x, m, k, -, w₁, w₂⟩ <;> rcases w' with ⟨own', w₁', w₂'⟩ | ⟨x', m', k', -, w₁', w₂'⟩
    · cases w₂.symm.trans u; cases w₂'.symm.trans u'
      have : (e :: H).length + 1 = lockK o.t + 1 := by
        have a := mt hd.2 (by rw [w₁]; nofun); have b := hn.1 (by rw [w₂]; rfl); rw [List.length_cons] at *; omega
      rw [this, e₀, e₁]; exact (twin_finish kb st st' _).stow ..
    · exact absurd (hd.2 (hd'.1 (by rw [w₁']; rfl))) (by rw [w₁]; nofun)
    · exact absurd (hd'.2 (hd.1 (by rw [w₁]; rfl))) (by rw [w₁']; nofun)
    · cases (w₂ nd).1.symm.trans u; cases (w₂' nd').1.symm.trans u'
      rw [List.length_cons] at lt
      rcases ih c₂ s.tail s'.tail (by omega) _ w₁ _ w₁' with v | ⟨_, _, v, sp, -, nx⟩ <;> cases v
      rw [show e'.1 = e.1 from c₁]
      exact (nx lt _ _ _ fun v => by rw [sp, v]; rfl).stow ..
/-- The message before a write lists one entry for all receivers. -/
theorem Goes.flat (s : Goes g o σ H) (e : H.length + 2 = writeK o.t) :
    ∀ a b, (bodyOf (keyRun g o σ H).1.1).entry a = (bodyOf (keyRun g o σ H).1.1).entry b := by
  have st : o.x.i ∈ storers o.t := by_contra fun u => by
    have d := (departs_iff kb mem).2 u; have := (s.old kb ok mem d).1; have := old_numbers d; omega
  have tw := twin_at kb ok mem rfl rfl mem st st rfl s s (by omega)
  rcases s.cases kb ok mem with ⟨-, -, a, m, k, -, -, -, -, -, al, -⟩ | ⟨-, a, c, m, k, -, -, -, p, -, -, w, hd, sent, -⟩
  · have := al.1.le; have := lock_lt o.t; omega
  have h : headOf (keyRun g o σ H).2.1 = some (.send m k) := by simp [headOf, p, w, hd]
  rcases tw _ h _ h with v | ⟨_, _, v, -, u, -⟩ <;> cases v
  rw [sent]; exact (u e).2.2 _
/-- A write comes from the steps after the last message before it. -/
theorem wrote_from {e y} (w : (keyRun g o σ (e :: H)).2.2 = some y) : Goes g o σ H ∧ InLate o σ (e :: H) (keyRun g o σ (e :: H)) ∧ H.length + 2 = writeK o.t ∧
    ∃ c m k, (keyRun g o σ H).2.1.phases 0 = some c ∧ headOf (keyRun g o σ H).2.1 = some (.send m k) ∧ m.spread = false ∧
      (stow (ora g) c.own (k e.1 e.1.list)).2 = some y := by
  have s : Goes g o σ H := by_contra fun n => by rw [key_dead n] at w; cases w
  rcases key_step (e := e) kb mem s (s.cases kb ok mem) with u | u | ⟨u, v⟩
  · cases u.2.symm.trans w
  · cases u.2.1.symm.trans w
  have s' : Goes g o σ (e :: H) := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, _⟩ := u; ⟨_, x⟩
  have n : H.length + 2 = writeK o.t := (s'.stage kb ok mem).2.2.2.2.2.2.2.2.2.2.2.1.1 (by rw [w]; rfl)
  refine ⟨s, u, n, ?_⟩
  have nd : ¬ Departs o.x.i o.t := fun d => by rw [(s'.old kb ok mem d).2.1] at w; cases w
  rcases v with ⟨_, v, -⟩ | ⟨c, m, k, p, h, v⟩
  · have := mt (s.head kb ok mem).2 (by rw [v]; nofun); have := lock_lt o.t; omega
  have fl : m.spread = false := by
    obtain ⟨k', y', w', hd, q⟩ : ∃ k' y', c.wait = some k' ∧ c.log.head? = some y' ∧ y'.1 = m := by
      simp only [headOf, p, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨k', a, y', b, q⟩ := h; cases q; exact ⟨_, _, a, b, rfl⟩
    exact q ▸ (((s.stage kb ok mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n).2 (_, _, _, _) (by simp only [lastOf, p, hd]; rfl)).2
  exact ⟨c, m, k, p, h, fl, by rw [← w, (v nd).2, fl]; rfl⟩
/-- The write: its public part, the empty echo among the parties that store, and a private part that nothing reads. -/
theorem key_wrote {y} (w : (keyRun g o σ H).2.2 = some y) : Goes g o σ H ∧ H.length + 1 = writeK o.t ∧ o.x.i ∈ storers o.t ∧
    (keyRun g o σ H).1.1 = .sent {} ∧ echoOf (keyRun g o σ H).2.1 = storers o.t ∧ y.1.runNo = code o.x.rid ∧ G.members y.1.committee = storers o.t ∧
    y.1.keyNo = (keyIn o.t).elim (code o.x.rid) (·.keyNo) ∧ (∀ z ∈ lastOf (keyRun g o σ H).2.1 0, z.2.1 = false ∧ z.2.2.1 = false) ∧
    ∀ e H₀, H = e :: H₀ → ∀ v, keyRun g o σ ((e.1, 0, v) :: H₀) = keyRun g o σ H := by
  rcases H with _ | ⟨e, H⟩
  · cases w
  obtain ⟨s, ⟨-, a, c, m, k, -, -, -, p, -, -, -, hd, sent, al⟩, -, c₀, m₀, k₀, p₀, h₀, fl, -⟩ := wrote_from kb ok mem w
  rcases al with ⟨nw, -⟩ | ⟨n, nd, rfl, key, x, f, nw, -⟩ | ⟨nw, -⟩
  · cases nw.symm.trans w
  swap; · cases nw.symm.trans w
  cases nw.symm.trans w
  refine ⟨⟨_, sent⟩, n, by_contra fun u => nd ((departs_iff kb mem).2 u), sent, by simp only [echoOf, p, hd, Option.elim_some], f.1, f.2.1, f.2.2.1, fun z u => ?_, fun e' H₀ q v => ?_⟩
  · simp only [lastOf, p, hd, Option.map_some, Option.mem_def, Option.some.injEq] at u; subst u; exact ⟨rfl, rfl⟩
  · cases q
    simp only [headOf, p₀, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₀
    obtain ⟨k', w', ⟨m', b'⟩, hd', q⟩ := h₀
    cases q
    rw [key_cons s, key_cons s, replied_late p₀, replied_late p₀]
    simp only [Sessions.took, w', hd', show m'.spread = false from fl, Bool.false_eq_true, if_false]
/-- A resharing keeps the public key. -/
theorem key_kept {y} (w : (keyRun g o σ H).2.2 = some y) : ∀ k₀ ∈ keyIn o.t, y.1.rho = k₀.rho ∧ y.1.t = k₀.t := by
  rcases H with _ | ⟨e, H⟩
  · cases w
  obtain ⟨-, ⟨-, a, c, m, k, -, -, -, -, -, -, -, -, -, al⟩, -⟩ := wrote_from kb ok mem w
  rcases al with ⟨nw, -⟩ | ⟨-, -, -, key, x, f, nw, -⟩ | ⟨nw, -⟩
  · cases nw.symm.trans w
  · cases nw.symm.trans w; exact f.2.2.2
  · cases nw.symm.trans w
/-- The transcript of the present run follows from the task and the common parts. -/
theorem key_script (e₀ : o'.t = o.t) (mem' : o'.x.i ∈ everyone o.t) (e : H'.map (·.1) = H.map (·.1)) (s : Goes g o σ H) (s' : Goes g o' σ' H') :
    scriptOf (keyRun g o' σ' H').2.1 = scriptOf (keyRun g o σ H).2.1 ∧
      scriptOf (keyRun g o σ H).2.1 = some ⟨o.t, H.map (·.1) ++ [({} : Broadcast G)]⟩ := by
  have one {o : Origin G} {σ H} (kb : ¬ isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (s : Goes g o σ H) :
      scriptOf (keyRun g o σ H).2.1 = some ⟨o.t, H.map (·.1) ++ [({} : Broadcast G)]⟩ := by
    rcases s.cases kb ok mem with ⟨ph, -, a, s, k, ba, tr, -⟩ | ⟨-, a, c, s, k, -, -, -, p, tr, -⟩
    · simp only [scriptOf, ph 0, ba, tr]
    · simp only [scriptOf, p, tr]
  rw [one kb ok mem s, one (e₀ ▸ kb) (e₀ ▸ ok) (e₀ ▸ mem') s', e₀, e]; exact ⟨rfl, rfl⟩
/-- Lemma 3 for one party: two replies that lead to a write, and list the same entries for honest parties, store one share. -/
theorem wrote_one (hG : G.Ok) {e e' y y'} (w : (keyRun g o σ (e :: H)).2.2 = some y) (w' : (keyRun g o σ (e' :: H)).2.2 = some y')
    (u : ∀ k ∈ storers o.t \ G.corrupt, e.1.list k = e'.1.list k) : y = y' := by
  obtain ⟨s, -, n, c, m, k, p, h, -, v⟩ := wrote_from kb ok mem w
  obtain ⟨-, -, -, c', m', k', p', h', -, v'⟩ := wrote_from kb ok mem w'
  cases p.symm.trans p'; cases h.symm.trans h'
  have st := (key_wrote kb ok mem w).2.2.1
  rcases twin_at kb ok mem rfl rfl mem st st rfl s s (by omega) _ h _ h with x | ⟨_, _, x, -, f, -⟩ <;> cases x
  rcases (f n).2.1 hG e.1 _ e'.1 _ u with x | x | x
  · rw [x] at v; cases v
  · rw [x] at v'; cases v'
  · rw [x, v'] at v; exact (Option.some.inj v).symm
/-- Lemma 3 across parties: on the same common parts, a reply that makes one party write makes each storing party write the same public part,
if it lists the party's own entry. -/
theorem wrote_all (e₀ : o'.t = o.t) (e₁ : o'.x.rid = o.x.rid) (mem' : o'.x.i ∈ storers o.t) (c : H'.map (·.1) = H.map (·.1)) {e y v}
    (w : (keyRun g o σ (e :: H)).2.2 = some y) (s' : Goes g o' σ' H') (own : e.1.list o'.x.i = (bodyOf (keyRun g o' σ' H').1.1).entry o'.x.i) :
    ∃ x, (keyRun g o' σ' ((e.1, 0, v) :: H')).2.2 = some (y.1, x) := by
  have mem₁ : o'.x.i ∈ everyone o.t := by
    rcases o with ⟨t, _⟩
    cases t <;> first | exact (kb rfl).elim | exact mem_union_left _ mem' | exact mem_union_right _ mem'
  have len : H'.length = H.length := by simpa using congrArg List.length c
  obtain ⟨s, -, n, a, m, k, p, h, fl, u⟩ := wrote_from kb ok mem w
  have tw := twin_at kb ok mem e₀ e₁ mem₁ (key_wrote kb ok mem w).2.2.1 mem' c s s' (by omega) _ h
  rcases s'.cases (e₀ ▸ kb) (e₀ ▸ ok) (e₀ ▸ mem₁) with ⟨-, -, _, _, _, -, -, -, -, -, al, -⟩ | ⟨-, _, a', m', k', -, -, -, p', -, -, w', hd', sent, -⟩
  · have := al.1.le; have := lock_lt o.t; rw [e₀] at *; omega
  rcases tw (.send m' k') (by simp [headOf, p', w', hd']) with x | ⟨_, _, x, sp, f, -⟩ <;> cases x
  obtain rfl := (f n).1
  have pa : a'.party = o'.x.i := key_owned.2.1 0 a' p'
  rw [sent] at own
  have tk : Sessions.took a' e.1 0 (fun _ _ => true) = some (.inr (k' e.1 e.1.list)) := by
    rw [took_clear fun z u => by cases hd'.symm.trans u; exact ⟨fun _ => by simp only [sp, fl, pa]; exact own, fun _ _ => rfl⟩]
    simp [w', hd', sp, fl]
  rw [key_cons s', replied_late p', tk]
  dsimp only
  rw [if_neg fun d => (departs_iff (e₀ ▸ kb) (e₀ ▸ mem₁)).1 d (e₀ ▸ mem')]
  obtain ⟨x, hx⟩ : ∃ x, (stow (ora g) a'.own (k' e.1 e.1.list)).2 = some (y.1, x) := by
    have := (stow_own (ω := ora g) a.own a'.own (k' e.1 e.1.list)).2
    rw [u] at this
    obtain ⟨z, hz, q⟩ := Option.map_eq_some_iff.1 this
    exact ⟨z.2, hz.trans (congrArg some (Prod.ext q rfl))⟩
  exact ⟨x, hx⟩
/-- On the same common parts two parties that write store the same public part. -/
theorem wrote_same (e₀ : o'.t = o.t) (e₁ : o'.x.rid = o.x.rid) (mem' : o'.x.i ∈ everyone o.t) (c : H'.map (·.1) = H.map (·.1)) {y y'}
    (w : (keyRun g o σ H).2.2 = some y) (w' : (keyRun g o' σ' H').2.2 = some y') : y'.1 = y.1 := by
  have st := iff_of_true (key_wrote kb ok mem w).2.2.1 (e₀ ▸ (key_wrote (e₀ ▸ kb) (e₀ ▸ ok) (e₀ ▸ mem') w').2.2.1)
  rcases H with _ | ⟨e, H⟩
  · cases w
  rcases H' with _ | ⟨e', H'⟩
  · cases w'
  obtain ⟨c₁, c₂⟩ := List.cons.inj c
  obtain ⟨s, -, n, a, m, k, p, h, -, u⟩ := wrote_from kb ok mem w
  obtain ⟨s', -, -, a', m', k', p', h', -, u'⟩ := wrote_from (e₀ ▸ kb) (e₀ ▸ ok) (e₀ ▸ mem') w'
  rcases twin_at kb ok mem e₀ e₁ mem' (key_wrote kb ok mem w).2.2.1 (st.1 (key_wrote kb ok mem w).2.2.1) c₂ s s' (by omega) _ h _ h' with x | ⟨_, _, x, -, f, -⟩ <;> cases x
  obtain rfl := (f n).1
  have := (stow_own (ω := ora g) a.own a'.own (k' e.1 e.1.list)).2
  dsimp only at c₁
  rw [u, ← c₁, u'] at this
  exact Option.some.inj this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
