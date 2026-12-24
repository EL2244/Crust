import Moulin.JStepA
import SpongeJoin.JCallA
import SpongeJoin.JTied
import SpongeJoin.JFace
import SpongeJoin.JBorneA
/-! What depends on ML-KEM or on the pad in Moulin/JStepA, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
/-- Both sides give one answer and keep the relation. -/
def Follows (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (W : Num → Com) (hW : ∀ d, (W d).Fit) (E : Env) (pad : Tbl)
    (Ω : Pt → Big) (w : World Lang.Store) (s : Shadow) (t : RWorld K) (b : BK) (u L : Lim) (c : Cmd XQ) : Prop :=
  ∃ a w' s' t' b' gs' fs', Gives Ω (stepP code W E pad w c) (a, w') ∧
    Gives Ω (playR codec L (setup W hW) E (red code room W (setup W hW) E pad s c) t b) (((a, s'), t'), b') ∧
    Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w' s' t' b' gs' fs' (u.add c)

variable {L : Lim} {U : Setup} {E : Env} {pad : Tbl} {Ω : Pt → Big} {t t' : RWorld K} {b b' : BK} {α β : Type}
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
  cases answerT E pad p with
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
theorem Started.kind {σ : Type} {Q : Proc σ} {P : SP} (a : Started U W Ω b Q P) :
    (P.hd.kind = .keygen ↔ Q.task.e = .keygen) ∧ (P.hd.kind = .batch ↔ Q.task.e = .batch) :=
  let ⟨_, _, h, _⟩ := a.task; ⟨(st_task_kind h).1, (st_task_kind h).2.1⟩
end Threshold.Moulin.Ora
