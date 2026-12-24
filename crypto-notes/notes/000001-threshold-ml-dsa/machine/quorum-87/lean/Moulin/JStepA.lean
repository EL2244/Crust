import Moulin.JCallA
import Moulin.JCoinsDef
import Moulin.JErase
import Moulin.JFace
import Moulin.JStepLen
import Moulin.JBorneA
/-! Tools for the steps of the simulation: runs of commands, and what is kept when the store grows. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
/-- What a command uses of the budgets. -/
def Lim.add (u : Lim) (c : Cmd XQ) : Lim := ⟨u.n + c.isCall, u.k + c.isMake, u.r + c.isKeyRun, u.g + c.isKeygen⟩
def Lim.le (u L : Lim) : Prop := u.n ≤ L.n ∧ u.k ≤ L.k ∧ u.r ≤ L.r ∧ u.g ≤ L.g
/-- Both sides give one answer and keep the relation. -/
def Follows (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (W : Num → Com) (hW : ∀ d, (W d).Fit) (E : Env) (pad : Orc.Pad)
    (Ω : Pt → Big) (w : World Lang.Store) (s : Shadow) (t : RWorld K) (b : BK) (u L : Lim) (c : Cmd XQ) : Prop :=
  ∃ a w' s' t' b' gs' fs', Gives Ω (stepP code W E pad w c) (a, w') ∧
    Gives Ω (playR codec L (setup W hW) E (red code room W (setup W hW) E pad s c) t b) (((a, s'), t'), b') ∧
    Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w' s' t' b' gs' fs' (u.add c)

variable {L : Lim} {U : Setup} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {t t' : RWorld K} {b b' : BK} {α β : Type}
theorem st_play_bind {T : RC α} {f : α → RC β} {a : α} {r} (h : Gives Ω (playR codec L U E T t b) ((a, t'), b'))
    (k : Gives Ω (playR codec L U E (f a) t' b') r) : Gives Ω (playR codec L U E (T.bind f) t b) r := by
  unfold playR at h k ⊢
  rw [via_bind', via_bind']
  exact h.bind k
theorem st_play_map {T : RC α} {a : α} (h : Gives Ω (playR codec L U E T t b) ((a, t'), b')) (f : α → β) :
    Gives Ω (playR codec L U E (T.map f) t b) ((f a, t'), b') := st_play_bind h rfl
/-- One command, given as a program over the store. -/
theorem st_play_ask {c : RCmd K} {a : RAns K} {k : RAns K → RC α} {r}
    (h : Gives Ω ((rctrl U L.cap E L.n false t c).via (boxP codec L.k L.r) b) ((a, t'), b'))
    (hk : Gives Ω (playR codec L U E (k a) t' b') r) : Gives Ω (playR codec L U E (.ask c k) t b) r := by
  unfold playR at hk ⊢
  rw [Prog.via, via_bind']
  exact h.bind hk
theorem st_askR_box (g : Good Ω b) (p : XQ) :
    ∃ b', Gives Ω (playR codec L U E (askR E pad p) t b) ((oracleOf Ω E pad p, t), b') ∧ Grows b b' ∧ Good Ω b' := by
  unfold askR oracleOf
  cases Orc.answer id E pad p with
  | inl y => exact ⟨b, rfl, .refl b, g⟩
  | inr z =>
    have hr : (∃ x, route z = (.h x, Big.y)) ∨ ∃ c f, route z = (.ro c, f) := by
      unfold route
      split
      · exact .inl ⟨_, rfl⟩
      · split <;> exact .inr ⟨_, _, rfl⟩
    simp only [Sum.elim_inr]
    rcases hr with ⟨x, e⟩ | ⟨c, f, e⟩ <;> rw [e]
    · exact ⟨({ b.1 with τ := keep b.1.τ x (Ω (.h x)).y }, b.2), st_play_ask (a := .y (Ω (.h x)).y) (t' := t) rfl rfl,
        ⟨⟨List.prefix_refl _, fun _ _ h => h, fun _ _ h => h⟩, rfl, rfl⟩, ⟨g.ro, g.keys⟩⟩
    · exact ⟨noted Ω b c, st_play_ask (a := .big (Ω (.ro c))) (t' := t) rfl rfl, grows_noted c, g.noted c⟩
theorem st_askH_box (g : Good Ω b) (x : Bytes) :
    ∃ b', Gives Ω (playR codec L U E (askH x) t b) (((Ω (.h x)).y, t), b') ∧ Grows b b' ∧ Good Ω b' :=
  ⟨({ b.1 with τ := keep b.1.τ x (Ω (.h x)).y }, b.2), st_play_ask (a := .y (Ω (.h x)).y) (t' := t) rfl rfl,
    ⟨⟨List.prefix_refl _, fun _ _ h => h, fun _ _ h => h⟩, rfl, rfl⟩, ⟨g.ro, g.keys⟩⟩
theorem st_onto_box {T : Orc α} {a : α} (h : Gives (oracleOf Ω E pad) T a) (g : Good Ω b) :
    ∃ b', Gives Ω (playR codec L U E (onto (askR E pad) T) t b) ((a, t), b') ∧ Grows b b' ∧ Good Ω b' := by
  induction T generalizing b with
  | ret x => cases h; exact ⟨b, rfl, .refl b, g⟩
  | ask p k ih =>
    obtain ⟨b₁, h1, h2, h3⟩ := st_askR_box (L := L) (U := U) (E := E) (pad := pad) (t := t) g p
    obtain ⟨b₂, k1, k2, k3⟩ := ih _ h h3
    exact ⟨b₂, st_play_bind h1 k1, h2.trans k2, k3⟩
  | coin d k ih => exact h.elim
theorem st_onto_map' {Q A Q' A' : Type} (f : Q → Prog Q' A' A) (T : Prog Q A α) (g : α → β) : onto f (T.map g) = (onto f T).map g := by
  induction T with
  | ret x => rfl
  | ask p k ih => simp only [Prog.map, Prog.bind, onto, bind_assoc'] at ih ⊢; congr; funext a; exact ih a
  | coin d k ih => simp only [Prog.map, Prog.bind, onto] at ih ⊢; congr; funext a; exact ih a
/-- A call of the code: its events in the game, and their view through the reduction. -/
theorem st_both {code : Entry → Lang.Proc} {room Rep} (hR : Refines code room Rep) (e : Entry) (pub sec inp msg priv coins : Bytes)
    {ws : List (List Nat)} (hf : Ev.fault ∉ Lang.marks (oracleOf Ω E pad) (code e) [pub, sec, inp, msg, priv, coins])
    (hw : reveals (Lang.marks (oracleOf Ω E pad) (code e) [pub, sec, inp, msg, priv, coins]) <+: ws) (g : Good Ω b) :
    let l := Lang.trace (oracleOf Ω E pad) (code e) [pub, sec, inp, msg, priv, coins]
    Gives Ω (onto (askE E pad) ((code e).events [pub, sec, inp, msg, priv, coins])) l ∧
    ∃ b', Gives Ω (playR codec L U E (onto (askR E pad) (erased (code e) pub inp msg sec.length priv.length coins.length ws)) t b)
      ((l.map (see (codeMachine code)), t), b') ∧ Grows b b' ∧ Good Ω b' :=
  ⟨gives_onto (gives_askE Ω E pad) (Lang.events_gives ..), st_onto_box (erased_gives (hR.checked e).1 (hR.checked e).2.1 (hR.checked e).2.2
    _ _ _ _ _ _ _ _ (fault_noLeak hf) (reveals_noLeak _ ▸ hw)) g⟩

theorem st_map_val_ext {γ δ : Type} (h : Ext b b') {l : List γ} {n : γ → Nat} (f : γ → Bytes → δ) (hl : ∀ x ∈ l, n x < b.1.vals.length) :
    l.map (fun x => f x (b'.1.val (n x))) = l.map fun x => f x (b.1.val (n x)) :=
  List.map_congr_left fun x hx => by rw [h.val (hl x hx)]
theorem Box.stay {rp : RProc K} {P : SP} (a : Box U b rp P) (h : Ext b b') : Box U b' rp P where
  same := a.same
  cts := ⟨(st_map_val_ext h (fun x v => (x.1, x.2.1, v)) a.cts.2).trans a.cts.1, fun x hx => h.lt (a.cts.2 x hx)⟩
  sv := a.sv.ext h
  sk := fun r => (a.sk r).ext h
  rk := ⟨(st_map_val_ext h (fun x v => (x.1, v)) a.rk.2).trans a.rk.1, fun x hx => h.lt (a.rk.2 x hx)⟩
  seeds := ⟨(st_map_val_ext (n := id) h (fun _ v => v) a.seeds.2).trans a.seeds.1, fun x hx => h.lt (a.seeds.2 x hx)⟩
  pk := fun j hj hi hk => (a.pk j hj hi hk).ext h
  dk := let ⟨e, x⟩ := a.dk; ⟨e, h.keys _ _ x⟩
  psk := ⟨(st_map_val_ext (n := id) h (fun _ v => v) a.psk.2).trans a.psk.1, fun x hx => h.lt (a.psk.2 x hx)⟩
theorem DiskBox.stay {p : Party} {d : RDisk} {x : File} (a : DiskBox U b p d x) (h : Ext b b') : DiskBox U b' p d x :=
  ⟨a.same, fun j h1 h2 => (a.pk j h1 h2).ext h⟩
theorem RidAt.stay {P : SP} {rid : Y} {inp : Bytes} (a : RidAt U b P rid inp) (h : Ext b b') : RidAt U b' P rid inp :=
  let ⟨a1, a2, x, a3, a4⟩ := a; ⟨a1, a2, x, h.ro _ _ a3, a4⟩
theorem NonceAt.stay {P : SP} {c : Bytes} (a : NonceAt Ω b P c) (h : Ext b b') : NonceAt Ω b' P c :=
  let ⟨x, z, a1, a2, a3⟩ := a; ⟨x, z, h.ro _ _ a1, h.ro _ _ a2, a3⟩
variable {W : Num → Com} {Rep : Option SP → Lang.Store → Prop} {w w' : World Lang.Store} {keys keys' : List Key}
theorem Started.stay {σ : Type} {Q : Proc σ} {P : SP} (a : Started U W Ω b Q P) (h : Ext b b') : Started U W Ω b' Q P :=
  ⟨a.task, a.who, a.bytes, a.fresh, a.inv, a.nonce.stay h⟩
theorem Linked.stay {Q : Proc Lang.Store} {P : SP} {x : Nat × Face} {j : Nat} (a : Linked U E W Ω Rep w keys t b Q P x) (h : Ext b b')
    (hp : t'.procs[j]? = t.procs[x.1]?) (ha : t.appr ⊆ t'.appr) (hl : ∀ hd p k, .wrote hd p k ∈ t.log → .wrote hd p k ∈ t'.log)
    (hk : keys ⊆ keys') (hb : w.begun ⊆ w'.begun) : Linked U E W Ω Rep w' keys' t' b' Q P (j, x.2) where
  started := a.started.stay h
  rep := a.rep
  inv := a.inv
  box := let ⟨rp, a1, a2⟩ := a.box; ⟨rp, hp.trans a1, a2.stay h⟩
  appr := trivial
  face := a.face
  rid := fun rid e => let ⟨c, a1, a2, a3⟩ := a.rid rid e; ⟨c, a1, a2, a3.stay h⟩
  first := a.first
  wrote := fun k e => hl _ _ _ (a.wrote k e)
  born := fun pk h1 h2 => let ⟨k, a1, a2⟩ := a.born pk h1 h2; ⟨k, hk a1, a2⟩
  begun := fun hd rid i th I ms M l e => hb (a.begun hd rid i th I ms M l e)
  said := a.said
  loud := a.loud

theorem st_party_inj (hW : ∀ d, (W d).Fit) {p p' : Id} (h : p.2 < (W p.1).N) (h' : p'.2 < (W p'.1).N) (e : party p = party p') : p = p' := by
  have a := (hW p.1).2.2.2.1; have a' := (hW p'.1).2.2.2.1
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e3 := congrArg Fin.val e2
  simp only [Fin.val_ofNat] at e3
  exact Prod.ext (Fin.ext e1) (by omega)
theorem st_party_val (hW : ∀ d, (W d).Fit) {p : Id} (h : p.2 < (W p.1).N) : (party p).2.val = p.2 :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (hW p.1).2.2.2.1)
theorem st_after_snoc {o : Ops} (P : SP) (l : List Call) (c : Call) :
    after U o P (l ++ [c]) = (call o U (after U o P l) c.e c.inp c.msg).2.1 := by simp [after]
theorem st_after_keeps {o : Ops} (l : List Call) : ∀ P : SP, SInv U P → (after U o P l).p = P.p ∧ (after U o P l).hd = P.hd ∧
    (after U o P l).name = P.name ∧ (after U o P l).i = P.i ∧ (after U o P l).nonce = P.nonce := by
  induction l with
  | nil => exact fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons c l ih =>
    intro P hI
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := call_keeps (o := o) hI c.e c.inp c.msg
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih (call o U P c.e c.inp c.msg).2.1 (sinv_call hI ..)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩
theorem logged_mono {o : Ops} (l l' : List Call) : ∀ P : SP, logged U o P l ⊆ logged U o P (l ++ l') := by
  induction l with
  | nil => exact fun _ => List.nil_subset _
  | cons c l ih =>
    intro P
    rw [List.cons_append, logged, logged]
    exact List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ (ih _)⟩
theorem getD_take32 (b : Bytes) {i : Nat} (h : i < 128) : (b.take 32).getD (16 + i / 8) 0 = b.getD (16 + i / 8) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
theorem asked_take (b : Bytes) : asked (b.take 32) = asked b :=
  List.filter_congr fun i m => by rw [getD_take32 b (List.mem_range.1 m)]
theorem asked_mask {b : Bytes} {p : Id} (h : p.2 ∈ asked b) : oldId (party p).2 ∈ inMask b 16 := by
  obtain ⟨a, c⟩ := List.mem_filter.1 h
  have e : (oldId (party p).2).val = p.2 := Nat.mod_eq_of_lt (List.mem_range.1 a)
  exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by rw [e]; exact ⟨List.mem_range.1 a, c⟩)⟩
/-- The kind of a task is that of its entry. -/
theorem st_task_kind {e : Entry} {me d d' : Nat} {c c' : Com} {file : Option File} {inp : Bytes} {v : Nat} {x : E2E.Head × Option Y}
    (h : taskOf e me d d' c c' file inp v = some x) :
    (x.1.kind = .keygen ↔ e = .keygen) ∧ (x.1.kind = .batch ↔ e = .batch) ∧ (x.1.kind = .reshare ↔ e = .leave ∨ e = .join) := by
  cases e <;> simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h
  · obtain ⟨-, h⟩ := h; cases h; simp
  all_goals (obtain ⟨_, -, -, h⟩ := h; cases h; simp)
theorem Started.kind {σ : Type} {Q : Proc σ} {P : SP} (a : Started U W Ω b Q P) :
    (P.hd.kind = .keygen ↔ Q.task.e = .keygen) ∧ (P.hd.kind = .batch ↔ Q.task.e = .batch) :=
  let ⟨_, _, h, _⟩ := a.task; ⟨(st_task_kind h).1, (st_task_kind h).2.1⟩
theorem st_length_filePub {p : Party} {x : File} (h : FileOk W p x) : (filePub W p x).length = 8813 := by
  simp [filePub, length_bytesOf, (Orc.pk_facts x.key).1, length_encQ, h.key, head]
theorem st_length_fileSec {p : Party} {x : File} (h : FileOk W p x) : (fileSec W p x).length = 31424 := by
  rw [fileSec, List.length_append, length_body, h.share.1, h.share.2, length_flat (n := 64) fun j _ => by
    split
    · next c => exact (h.pk j c.1 c.2).1
    · exact List.length_replicate]
  simp [lenP]
end Threshold.Moulin
