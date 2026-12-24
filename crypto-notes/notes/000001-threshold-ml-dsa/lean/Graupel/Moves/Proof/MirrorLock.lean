import Graupel.Moves.Proof.MirrorLockBase
/-! # Across resharing: a party's code on both sides, call by call -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}
/-- The run from which a machine keeps its share. -/
abbrev org (v : Vault L kem) (i : Seat L) : Option Digest := (v.origin i).map (·.1)
/-- The stores just before a call: the mark of a run is named before a stream is read. -/
def ahead (v : Vault L kem) (mark : Bool) : KeyCall L kem.CT → Vault L kem
  | .point _ me _ rid _ => v.join rid (mark ∧ me.val < 128) | _ => v
theorem after_log (v w : Vault L kem) (i g x) : w.log <:+ (v.after w i g x).log ∧ (v.after w i g x).fallen = w.fallen ∧
    (v.after w i g x).inner = w.inner ∧ ∀ h k y, .used h k y true ∈ (v.after w i g x).log ↔ .used h k y true ∈ w.log := by
  cases x
  case link => simp only [Vault.after]; split <;> simp
  case keep => exact ⟨List.suffix_cons .., rfl, rfl, by simp [Vault.after, Vault.note]⟩
  all_goals exact ⟨List.suffix_rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩
theorem after_twin {v v' w w' : Vault L kem} (t : v.Twin v') (u : w.Twin w') (i g) {x x' : KeyCall L kem.CT}
    (e : x = x' ∨ ∃ r d h s s' n, x = .keep r d h s n ∧ x' = .keep r d h s' n) : (v.after w i g x).Twin (v'.after w' i g x') := by
  have ring := congrArg (update · i g) u.ring
  rcases e with rfl | ⟨r, d, h, s, s', n, rfl, rfl⟩
  swap; · exact { u with ring := ring, origin := congrArg (update · i _) t.origin, got := u.got }
  cases x
  case link =>
    simp only [Vault.after, t.ring, t.dest, t.link]; split
    exacts [{ u with ring := ring, link := rfl, got := u.got }, { u with ring := ring, got := u.got }]
  case send => exact { u with ring := ring, dest := by simp only [Vault.after, t.dest, t.fallen], got := u.got }
  case keep => exact { u with ring := ring, origin := congrArg (update · i _) t.origin, got := u.got }
  all_goals exact { u with ring := ring, got := u.got }
namespace Scene
variable {G : World E L kem} (X : Scene G)
/-- The hidden reads of the call stay in the stores' own tables. -/
def Mild (v : Vault L kem) : KeyCall L kem.CT → Prop
  | .sign .. => v.Outer (org v X.i)
  | .draw me _ d _ => me.val < 128 → v.Outer (org v X.i) ∨ X.Cov X.i.1 ∧ d ≠ .blinds
  | .send _ me .. => me.val < 128 → v.Outer (org v X.i) ∨ X.Cov X.i.1
  | .point _ me _ rid _ => (v.inner rid).getD (X.mark ∧ me.val < 128) = false
  | .keep .. => False
  | _ => True
/-- A call of the store on the left, once the mark is named. -/
def key (x : KeyCall L kem.CT) (v : Vault L kem) : x.Ans × Vault L kem :=
  let y := go X.need (store G.F X.i.2 x (v.ring X.i)) v; (y.1.1, v.after y.2 X.i y.1.2 x)
theorem eval_key (x v) : eval G.D.spot (stores G.F (tabled call) (.key X.i X.ek x) v) = X.key x v := by
  simp only [stores, eval_map, eval_serve]; rfl
theorem needs_log (p : Prog (Need L kem.CT) Need.Ans α) (v) : v.log <:+ (go X.need p v).2.log ∧
    (go X.need p v).2 = { v with log := (go X.need p v).2.log } := by
  induction p generalizing v with
  | ret a => exact ⟨List.suffix_rfl, rfl⟩
  | draw p k ih => exact ih ..
  | ask x k ih =>
    obtain ⟨a, b⟩ := X.need_log x v; obtain ⟨c, d⟩ := ih (X.need x v).1 (X.need x v).2
    exact ⟨a.trans c, d.trans (congrArg (fun u : Vault L kem => { u with log := (go X.need (k (X.need x v).1) (X.need x v).2).2.log }) b)⟩
theorem key_log (x v) : v.log <:+ (X.key x v).2.log ∧ (X.key x v).2.fallen = v.fallen ∧ (X.key x v).2.inner = v.inner := by
  obtain ⟨a, b⟩ := X.needs_log (store G.F X.i.2 x (v.ring X.i)) v
  obtain ⟨c, d, e, -⟩ := after_log v (go X.need (store G.F X.i.2 x (v.ring X.i)) v).2 X.i (go X.need (store G.F X.i.2 x (v.ring X.i)) v).1.2 x
  exact ⟨a.trans c, d.trans (by rw [b]), e.trans (by rw [b])⟩
variable {X} {v v' w w' : Vault L kem} {m : Memory E L} {b : Base L}
theorem Hold.of (h : X.Hold v v' m b) (t : w.Twin w') (l : ∀ g k x, .used g k x true ∈ w.log ↔ .used g k x true ∈ v.log)
    (l' : ∀ g k x, .used g k x true ∈ w'.log ↔ .used g k x true ∈ v'.log) (inner : ∀ d, v'.inner d = some false → w'.inner d = some false)
    (fallen : w'.fallen = v'.fallen) : X.Hold w w' m b := by
  have out {o} (u : v'.Outer o) : w'.Outer o := let ⟨d, a, c⟩ := u; ⟨d, a, inner d c⟩
  have hid (g) : w'.Hidden g ↔ v'.Hidden g := by simp only [Vault.Hidden, fallen]
  refine ⟨⟨t, fun g k x u => (h.same.covers g k x ((l ..).1 u)).imp fun _ a => ⟨a.1, (l' ..).2 a.2⟩,
      fun g k x u => (l ..).2 (h.same.back g k x ((l' ..).1 u))⟩,
    ⟨fun s o k x n u => (h.tie.coin s o k x n ((l' ..).1 u)).imp_left out, fun c o i j k y u => (h.tie.pair c o i j k y ((l' ..).1 u)).imp_left out,
      fun g k d lo hi p u => (h.tie.point g k d lo hi p ((l' ..).1 u)).imp (inner d) (.imp_left fun a => ⟨a.1, (hid g).2 a.2⟩),
      by simpa only [hid] using h.tie.pads, by simpa only [hid] using h.tie.values, fallen ▸ h.tie.full, h.tie.stock⟩,
    h.low.mono (List.Subset.refl _) Set.Subset.rfl fun _ ⟨g, k, u⟩ => ⟨g, k, (l' ..).2 u⟩, h.tidy, h.calm, ?_⟩
  rw [← t.fallen, fallen, h.same.fallen]; exact h.honest
theorem Hold.join (h : X.Hold v v' m b) (d a) : X.Hold (v.join d a) (v'.join d a) m b :=
  h.of { h.same.toTwin with inner := by simp only [Vault.join, h.same.inner], got := h.same.got } (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun e u => by
      by_cases c : e = d
      · subst c; simp [Vault.join, u]
      · simpa [Vault.join, c] using u) rfl
/-- A need is fair if its read is quiet under each name that it can have. -/
def Fair (X : Scene G) (v : Vault L kem) (x : Need L kem.CT) : Prop :=
  ∀ u k y, x = .prf u k y → ∀ l, ∀ g ∈ ({ v with log := l } : Vault L kem).label X.i u, Quiet X.Cov v g y
theorem Hold.needs (c : X.Set) (h : X.Hold v v' m b) {p : Prog (Need L kem.CT) Need.Ans α} (e : Every (X.Fair v) p)
    (top : ∀ e ∈ (go X.need p v).2.log, .event e ∈ X.led) : ∃ w γ,
    go X.need' p (v', m, b) = ((go X.need p v).1, w, m, { b with gate := γ }) ∧ X.Hold (go X.need p v).2 w m { b with gate := γ } := by
  obtain ⟨a, ⟨l, e1⟩, γ, e2, e3⟩ := go_lock (h := X.need) (h' := X.need') (Top := fun u => ∀ e ∈ u.log, .event e ∈ X.led)
    (fun u t => (∃ l, u = { v with log := l }) ∧ ∃ γ, t.2 = (m, { b with gate := γ }) ∧ X.Hold u t.1 m { b with gate := γ })
    (fun x s u y q => u y ((X.need_log x s).1.subset q))
    (fun x s ⟨t, _⟩ f ⟨⟨l, e1⟩, γ, e2, e3⟩ u => by
      cases e2
      obtain ⟨w, γ', a1, a2⟩ := e3.need c x u fun u k y q g z => (f u k y q l g (e1 ▸ z)).twin (by rw [e1])
      rw [a1]; exact ⟨rfl, ⟨_, by rw [(X.need_log x s).2, e1]⟩, γ', rfl, a2⟩) e v (v', m, b) ⟨⟨_, rfl⟩, b.gate, rfl, h⟩ top
  exact ⟨_, γ, Prod.ext a (Prod.ext rfl e2), e3⟩
theorem quiet_two {Cov} {g : Label L kem.CT} {x} (t : Twofold x) (n : ∀ rid lo hi pad, x = .point rid lo hi pad → v.inner rid = some false) :
    Quiet Cov v g x := ⟨fun _ _ _ u => (u t).elim, fun _ _ _ _ _ _ e => (e ▸ t).elim, n⟩
theorem fair_two {u k x} (t : Twofold x) (n : ∀ rid lo hi pad, x = .point rid lo hi pad → v.inner rid = some false) : X.Fair v (.prf u k x) :=
  fun _ _ _ e _ _ _ => by cases e; exact quiet_two t n
theorem fair_hk {k x} (n : ∀ rid lo hi pad, x ≠ .point rid lo hi pad) : X.Fair v (.prf .hk k x) := fun _ _ _ e _ _ q => by
  cases e; cases q; exact ⟨nofun, nofun, fun _ _ _ _ e => (n _ _ _ _ e).elim⟩
theorem fair_own {k x} (n : ∀ rid lo hi pad, x ≠ .point rid lo hi pad)
    (o : v.Outer (org v X.i) ∨ X.Cov X.i.1 ∧ (∀ y, x ≠ .base y) ∧ ∀ me f w, x ≠ .draw me f .blinds w) : X.Fair v (.prf (.held X.i.2) k x) :=
  fun _ _ _ e _ _ q => by
    cases e; simp only [Vault.label, if_true, Option.mem_def, Option.some.injEq] at q; subst q
    exact ⟨fun _ _ e _ => by cases e; exact o, nofun, fun _ _ _ _ e => (n _ _ _ _ e).elim⟩
theorem fair_store {x} (q : X.Mild v x) (g : Ring kem) : Every (X.Fair (ahead v X.mark x)) (store G.F X.i.2 x g) := by
  have none {y : Need L kem.CT} (n : ∀ u k x, y ≠ .prf u k x) : X.Fair v y := fun _ _ _ e => (n _ _ _ e).elim
  cases x with
  | sign j y =>
    refine every_map _ (every_call fun _ _ _ e _ _ z => ?_)
    cases e; cases z
    refine ⟨fun s o e _ => .inl ?_, fun _ _ _ _ _ e _ => ?_, nofun⟩ <;> split_ifs at e <;> cases e <;> exact q
  | draw me f d w =>
    refine every_map _ ?_; dsimp only; split_ifs with c
    exacts [every_call (fair_own nofun ((q c).imp_right fun a => ⟨a.1, nofun, fun _ _ _ e => by cases e; exact a.2 rfl⟩)), every_call (fair_hk nofun)]
  | send r me f k tid d =>
    refine every_bind ?_ fun _ => every_bind (every_call (none nofun)) fun _ => trivial
    dsimp only; split_ifs with c
    exacts [every_call (fair_own nofun ((q c).imp_right fun a => ⟨a, nofun, nofun⟩)), every_call (fair_hk nofun)]
  | link r me k tid got =>
    simp only [store]; cases g.sent r k
    exacts [trivial, every_bind (every_call (fair_two trivial nofun)) fun _ => every_bind (every_call (none nofun)) fun _ =>
      every_bind (every_call (fair_two trivial nofun)) fun _ => trivial]
  | point r me k rid pad =>
    refine every_map _ (every_call (fair_two trivial fun _ _ _ _ e => ?_))
    cases e; simp only [ahead, Vault.join, update_self]; exact congrArg some q
  | tag ref y => cases ref <;> exact every_map _ (every_call (fair_two trivial nofun))
  | test ref y t => cases ref <;> exact every_map _ (every_call (fair_two trivial nofun))
  | keep => exact q.elim
theorem go_key (x) (v' : Vault L kem) (s) : go G.reply (stores G.F relayed (.key X.i X.ek x) v') s =
    let y := go X.need' (store G.F X.i.2 x (v'.ring X.i)) (v', s); ((y.1.1, v'.after y.2.1 X.i y.1.2 x), y.2.2) := by
  simp only [stores, go_map, go_serve]; rfl
theorem Hold.after (h : X.Hold v v' m b) {m b} (h' : X.Hold w w' m b) (g) {x x' : KeyCall L kem.CT}
    (e : x = x' ∨ ∃ r d h s s' n, x = .keep r d h s n ∧ x' = .keep r d h s' n) : X.Hold (v.after w X.i g x) (v'.after w' X.i g x') m b :=
  h'.of (after_twin h.same.toTwin h'.same.toTwin _ _ e) (after_log ..).2.2.2 (after_log ..).2.2.2
    (fun _ u => (after_log v' w' X.i g x').2.2.1 ▸ u) (after_log ..).2.1
theorem Hold.key (c : X.Set) (h : X.Hold v v' m b) {x} (e : Every (X.Fair v) (store G.F X.i.2 x (v.ring X.i)))
    (top : ∀ e ∈ (X.key x v).2.log, .event e ∈ X.led) : ∃ w γ, go G.reply (stores G.F relayed (.key X.i X.ek x) v') (m, b) =
      (((X.key x v).1, w), m, { b with gate := γ }) ∧ X.Hold (X.key x v).2 w m { b with gate := γ } := by
  obtain ⟨w, γ, a1, a2⟩ := h.needs c e fun y q => top y ((after_log ..).1.subset q)
  exact ⟨_, γ, by rw [go_key, h.same.ring, a1]; rfl, h.after a2 _ (.inl rfl)⟩
/-- The call keep does not read the share while the machine is honest. -/
theorem Hold.keep (c : X.Set) (h : X.Hold v v' m b) (r d k s s' n) (top : ∀ e ∈ (X.key (.keep r d k s n) v).2.log, .event e ∈ X.led) :
    ∃ w γ, go G.reply (stores G.F relayed (.key X.i X.ek (.keep r d k s' n)) v') (m, b) = (((), w), m, { b with gate := γ }) ∧
      X.Hold (X.key (.keep r d k s n) v).2 w m { b with gate := γ } := by
  let p : Prog (Need L kem.CT) Need.Ans (Party → Key) := each 128 fun j => if j = X.i.2 then pure 0 else
    call (Need.prf (.made r (newNo j)) ((v.ring X.i).made r (newNo j)) (.stored d (min X.i.2 j) (max X.i.2 j)))
  have hk {u u' : Vault L kem} {b} (z : X.Hold u u' m b) (y a a') :
      X.need (.prf .hk y (.coinKey k a)) u = (G.D.side (.inl (.inr X.i)), u) ∧
      X.need' (.prf .hk y (.coinKey k a')) (u', m, b) = (G.D.side (.inl (.inr X.i)), u', m, b) := by
    have o : u.Hidden (.hk X.i) := ⟨z.honest, z.honest⟩
    simp only [Scene.need, need', nest, supply, Vault.read, Vault.label, if_pos o, z.same.hidden]
    exact ⟨rfl, rfl⟩
  have left (s) : store G.F X.i.2 (.keep r d k s n) (v.ring X.i) = p >>= fun pair => (fun c => ((), { v.ring X.i with held := update pair X.i.2 c })) <$>
    call (Need.prf .hk (v.ring X.i).hk (.coinKey k (record G.F X.i.2 s n pair))) := rfl
  obtain ⟨w, γ, a1, a2⟩ := h.needs c (p := p) (every_each fun j => every_ite (fun _ => trivial) fun _ => every_call (fair_two trivial nofun))
    fun y q => top y ((after_log ..).1.subset (by rw [left, go_bind]; exact (X.needs_log ..).1.subset q))
  refine ⟨v'.after w X.i { v.ring X.i with held := update (go X.need p v).1 X.i.2 (G.D.side (.inl (.inr X.i))) } (.keep r d k s' n), γ, ?_, ?_⟩
  · rw [go_key, h.same.ring, left, go_bind, a1, go_map, go_call, (hk a2 _ 0 _).2]
  · rw [Scene.key, left, go_bind, go_map, go_call, (hk a2 _ _ 0).1]
    exact h.after a2 _ (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩)

/-! ## The calls of a party's code -/
variable (X)
/-- The trace, the stores and the ledger on the left, and the answers there. -/
abbrev _root_.Graupel.Reshare.Moves.Mirror.Lane (E : Evaluator) (L : Line) (kem : Kem) := Trace E L × Shelf L kem
def ask := nest (beneath G.F G.D.spot G.D.oracles) (serving G.F G.pick X.i X.ek X.mark)
/-- The left side has not passed the last trace and the last ledger. -/
def Top (s : Lane E L kem) : Prop := s.1.hashed ⊆ X.tr.hashed ∧ s.1.strings <:+ X.tr.strings ∧ s.2.2 ⊆ X.led
structure Lock (s : Lane E L kem) (t : Vault L kem × Memory E L × Base L) : Prop where
  (logs : ∀ e ∈ s.2.1.log, .event e ∈ s.2.2) (hold : X.Hold s.2.1 t.1 t.2.1 t.2.2)
/-- The strings after a call. -/
def strung (tr : Trace E L) : KeyCall L kem.CT → Trace E L
  | .sign _ (.coins _ string .coinOpener _) | .draw _ string .nonce _ => { tr with strings := string :: tr.strings } | _ => tr
theorem strung_up (tr : Trace E L) (x : KeyCall L kem.CT) : (strung tr x).hashed = tr.hashed ∧ tr.strings <:+ (strung tr x).strings := by
  unfold strung; split <;> simp
/-- The ledger just before a call. -/
def ledged (l : List (Mark L kem.CT)) : KeyCall L kem.CT → List (Mark L kem.CT)
  | .point _ _ _ rid _ => .joined rid :: l | _ => l
theorem ask_key (x) (s : Lane E L kem) : X.ask (.key x) s = if (strung s.1 x).Alive G.F G.pick then
    let u := ahead s.2.1 X.mark x; let r := X.key x u
    (r.1, strung s.1 x, r.2, ledger G.F (ledged s.2.2 x) u r.2 (.key X.i X.ek x) r.1) else (Classical.arbitrary _, strung s.1 x, s.2) := by
  have e (t : Shelf L kem) : go (beneath G.F G.D.spot G.D.oracles) (door (.key X.i X.ek x)) t =
      ((X.key x t.1).1, (X.key x t.1).2, ledger G.F t.2 t.1 (X.key x t.1).2 (.key X.i X.ek x) (X.key x t.1).1) := by
    rw [← eval_key]; rfl
  have s' : serving G.F G.pick X.i X.ek X.mark (.key x) s.1 = (·, strung s.1 x) <$> if (strung s.1 x).Alive G.F G.pick then
      (match x with | .point _ me _ rid _ => door (.join rid (X.mark ∧ me.val < 128)) | _ => pure ()) >>= fun _ => door (.key X.i X.ek x)
      else pure (Classical.arbitrary _) := rfl
  simp only [ask, nest, s', go_map, go_ite]
  split_ifs
  · rw [go_bind, e]
    cases x <;> first | rfl | simp [door, beneath, shelf, stores, ledger, noted, warned, ahead, ledged, Vault.join]
  · rfl
theorem ledger_up (l : List (Mark L kem.CT)) (v w x y) : l ⊆ ledger G.F l v w x y := List.subset_append_right ..
theorem ledger_logs {l : List (Mark L kem.CT)} {v w : Vault L kem} (x y) (s : v.log <:+ w.log) (h : ∀ e ∈ v.log, .event e ∈ l) :
    ∀ e ∈ w.log, .event e ∈ ledger G.F l v w x y := fun e u => by
  obtain ⟨n, q⟩ := s
  rw [← q] at u
  rcases List.mem_append.1 u with u | u
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ?_)))
    rw [← q]; simpa using u
  · exact ledger_up _ _ _ _ _ (h e u)
theorem ledged_up (l : List (Mark L kem.CT)) (x) : l ⊆ ledged l x := by unfold ledged; split <;> simp
theorem ahead_log (v : Vault L kem) (a x) : (ahead v a x).log = v.log ∧ (ahead v a x).ring = v.ring ∧ (ahead v a x).origin = v.origin ∧
    (ahead v a x).link = v.link ∧ (ahead v a x).fallen = v.fallen := by cases x <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Each call extends the trace and the ledger. -/
def _root_.Graupel.Reshare.Moves.Mirror.Lane.Up (s s' : Lane E L kem) : Prop :=
  s.1.hashed ⊆ s'.1.hashed ∧ s.1.strings <:+ s'.1.strings ∧ s.2.2 ⊆ s'.2.2
theorem _root_.Graupel.Reshare.Moves.Mirror.Lane.Up.trans {s s' s'' : Lane E L kem} (a : s.Up s') (b : s'.Up s'') : s.Up s'' :=
  ⟨List.Subset.trans a.1 b.1, a.2.1.trans b.2.1, List.Subset.trans a.2.2 b.2.2⟩
theorem ask_up (x) (s : Lane E L kem) : s.Up (X.ask x s).2 := by
  cases x with
  | oracle z => exact ⟨List.Subset.refl _, List.suffix_rfl, List.Subset.refl _⟩
  | hash y => exact ⟨List.subset_cons_self .., List.suffix_rfl, List.Subset.refl _⟩
  | key y =>
    rw [ask_key]; split_ifs
    exacts [⟨(strung_up ..).1 ▸ List.Subset.refl _, (strung_up ..).2, List.Subset.trans (ledged_up ..) (ledger_up ..)⟩,
      ⟨(strung_up ..).1 ▸ List.Subset.refl _, (strung_up ..).2, List.Subset.refl _⟩]
theorem go_up (p : Reshare.Steps E L kem.CT α) (s : Lane E L kem) : s.Up (go X.ask p s).2 := by
  induction p generalizing s with
  | ret a => exact ⟨List.Subset.refl _, List.suffix_rfl, List.Subset.refl _⟩
  | draw p k ih => exact ih ..
  | ask x k ih => exact (X.ask_up x s).trans (ih ..)
variable {X} {s s' : Lane E L kem}
theorem Top.back (h : X.Top s') (u : s.Up s') : X.Top s := ⟨List.Subset.trans u.1 h.1, u.2.1.trans h.2.1, List.Subset.trans u.2.2 h.2.2⟩
theorem Top.first {β} {p : Reshare.Steps E L kem.CT α} {f : α → Reshare.Steps E L kem.CT β} (h : X.Top (go X.ask (p >>= f) s).2) :
    X.Top (go X.ask p s).2 := by rw [go_bind] at h; exact h.back (X.go_up ..)
theorem Top.alive (c : X.Set) {tr : Trace E L} {t} (h : X.Top (tr, t)) : tr.Alive G.F G.pick :=
  ⟨fun x u y v => c.alive.1 x (h.1 u) y (h.1 v), c.alive.2.1.sublist h.2.1.sublist, fun k u a l v => c.alive.2.2 k u a l (h.1 v)⟩
theorem Top.key (c : X.Set) {x} (h : X.Top (X.ask (.key x) s).2) : X.ask (.key x) s = let u := ahead s.2.1 X.mark x; let r := X.key x u
    (r.1, strung s.1 x, r.2, ledger G.F (ledged s.2.2 x) u r.2 (.key X.i X.ek x) r.1) := by
  rw [ask_key] at h ⊢; split_ifs at h ⊢ with a
  exacts [rfl, (a (h.alive c)).elim]
theorem Lock.logs_key (h : X.Lock s (v', m, b)) (x) : let u := ahead s.2.1 X.mark x; let r := X.key x u
    ∀ e ∈ r.2.log, .event e ∈ ledger G.F (ledged s.2.2 x) u r.2 (.key X.i X.ek x) r.1 :=
  ledger_logs _ _ (X.key_log ..).1 fun e u => ledged_up _ _ (h.logs e ((ahead_log ..).1 ▸ u))
theorem Lock.ahead (h : X.Lock s (v', m, b)) (x) : X.Hold (ahead s.2.1 X.mark x) (ahead v' X.mark x) m b := by
  cases x <;> first | exact h.hold | exact h.hold.join ..
/-- One call on both sides. -/
theorem Lock.call (c : X.Set) (h : X.Lock s (v', m, b)) (x) (q : ∀ y, x = .key y → X.Mild s.2.1 y) (top : X.Top (X.ask x s).2) : ∃ w γ,
    G.chore X.i X.ek X.mark (.own x) (v', m, b) = ((X.ask x s).1, w, m, { b with gate := γ }) ∧
    X.Lock (X.ask x s).2 (w, m, { b with gate := γ }) := by
  cases x with
  | oracle z =>
    refine ⟨v', b.gate, ?_, h.logs, h.hold⟩
    rcases z with z | z
    · simp only [World.chore, doing, relay, below, go_map, go_call, World.reply, World.ans_ora]; rfl
    · rfl
  | hash y => exact ⟨v', b.gate, rfl, h.logs, h.hold⟩
  | key y =>
    have e := top.key c
    rw [e] at top ⊢
    obtain ⟨w, γ, a1, a2⟩ := (h.ahead y).key c (fair_store (q y rfl) _) fun e u => top.2.2 (h.logs_key y e u)
    refine ⟨w, γ, ?_, h.logs_key y, a2⟩
    have : doing G.F X.i X.ek X.mark (.own (.key y)) v' = stores G.F relayed (.key X.i X.ek y) (Mirror.ahead v' X.mark y) := by cases y <;> rfl
    simp only [World.chore, this, a1]
theorem Lock.keep (c : X.Set) (h : X.Lock s (v', m, b)) (r d k x x' n) (top : X.Top (X.ask (.key (.keep r d k x n)) s).2) : ∃ w γ,
    G.chore X.i X.ek X.mark (.own (.key (.keep r d k x' n))) (v', m, b) = ((), w, m, { b with gate := γ }) ∧
    X.Lock (X.ask (.key (.keep r d k x n)) s).2 (w, m, { b with gate := γ }) := by
  have e := top.key c
  rw [e] at top ⊢
  obtain ⟨w, γ, a1, a2⟩ := h.hold.keep c r d k x x' n fun e u => top.2.2 (h.logs_key (.keep r d k x n) e u)
  exact ⟨w, γ, by simp only [World.chore, doing, a1], h.logs_key _, a2⟩
/-- What calls other than keep leave of the stores, where new marks are false. -/
structure Steady (i : Seat L) (v w : Vault L kem) : Prop where
  (origin : w.origin = v.origin) (inner : ∀ d, w.inner d = v.inner d ∨ v.inner d = none ∧ w.inner d = some false)
theorem Mild.steady {x} (q : X.Mild v x) (t : Steady X.i v w) : X.Mild w x := by
  have out (u : v.Outer (org v X.i)) : w.Outer (org w X.i) := by
    obtain ⟨d, a, e⟩ := u
    exact ⟨d, by simpa only [org, t.origin] using a, (t.inner d).elim (·.trans e) (·.2)⟩
  cases x
  case sign => exact out q
  case draw | send => exact fun u => (q u).imp_left out
  case point _ _ _ d _ => rcases t.inner d with e | ⟨-, e⟩ <;> simp only [Mild, e]; exacts [q, rfl]
  all_goals exact q
theorem key_origin {x} (n : ∀ r d h s k, x ≠ .keep r d h s k) : (X.key x v).2.origin = v.origin := by
  have e := congrArg (·.origin) (X.needs_log (store G.F X.i.2 x (v.ring X.i)) v).2
  cases x
  case link => simp only [key, Vault.after]; split <;> exact e
  case keep => exact (n _ _ _ _ _ rfl).elim
  all_goals exact e
theorem Steady.ask (t : Steady X.i v s.2.1) {x} (q : ∀ y, x = .key y → X.Mild v y) : Steady X.i v (X.ask x s).2.2.1 := by
  cases x with
  | key y =>
    rw [ask_key]; split_ifs
    swap; · exact t
    have q' := (q y rfl).steady t
    refine ⟨(key_origin (by rintro _ _ _ _ _ rfl; exact q')).trans ((ahead_log ..).2.2.1.trans t.origin), fun d => ?_⟩
    dsimp only; rw [(X.key_log ..).2.2]
    clear ‹Trace.Alive ..›
    cases y
    case point _ _ _ rid _ =>
      by_cases c : d = rid
      · subst c
        simp only [Mirror.ahead, Vault.join, update_self, show (s.2.1.inner d).getD _ = false from q']
        rcases t.inner d with e | e
        · cases z : v.inner d with
          | none => exact .inr ⟨rfl, trivial⟩
          | some a => exact .inl (congrArg some (by simpa only [Mild, e, z, Option.getD_some, eq_comm] using q'))
        · exact .inr ⟨e.1, trivial⟩
      · simpa only [Mirror.ahead, Vault.join, update_of_ne c] using t.inner d
    all_goals exact t.inner d
  | _ => exact t
/-- The calls of the program are mild. -/
abbrev Soft (X : Scene G) (v : Vault L kem) (p : Reshare.Steps E L kem.CT α) : Prop := Every (fun x => ∀ y, x = .key y → X.Mild v y) p
theorem go_own (p : Reshare.Steps E L kem.CT α) (t) :
    go (G.chore X.i X.ek X.mark) (own p) t = go (fun x => G.chore X.i X.ek X.mark (.own x)) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact ih ..
  | ask x k ih => exact ih ..
/-- A party's own code gives the same result on both sides. -/
theorem Lock.own (c : X.Set) (h : X.Lock s (v', m, b)) {p : Reshare.Steps E L kem.CT α} (e : X.Soft s.2.1 p) (top : X.Top (go X.ask p s).2) :
    ∃ w γ, go (G.chore X.i X.ek X.mark) (own p) (v', m, b) = ((go X.ask p s).1, w, m, { b with gate := γ }) ∧
      X.Lock (go X.ask p s).2 (w, m, { b with gate := γ }) := by
  obtain ⟨a, -, γ, e2, e3⟩ := go_lock (h := X.ask) (h' := fun x => G.chore X.i X.ek X.mark (.own x)) (Top := X.Top)
    (fun u t => Steady X.i s.2.1 u.2.1 ∧ ∃ γ, t.2 = (m, { b with gate := γ }) ∧ X.Lock u (t.1, m, { b with gate := γ }))
    (fun x u q => q.back (X.ask_up x u))
    (fun x u ⟨t, _⟩ f ⟨e1, γ, e2, e3⟩ q => by
      cases e2
      obtain ⟨w, γ', a1, a2⟩ := e3.call c x (fun y z => (f y z).steady e1) q
      rw [a1]; exact ⟨rfl, e1.ask f, γ', rfl, a2⟩) e s (v', m, b) ⟨⟨rfl, fun _ => .inl rfl⟩, b.gate, rfl, h⟩ top
  exact ⟨_, γ, (go_own ..).trans (Prod.ext a (Prod.ext rfl e2)), e3⟩
end Scene
end Graupel.Reshare.Moves.Mirror
