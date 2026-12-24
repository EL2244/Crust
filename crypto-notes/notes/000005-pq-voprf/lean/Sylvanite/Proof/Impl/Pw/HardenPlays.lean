import Sylvanite.Spec.Code.Pw.HardenPlay
import Sylvanite.Proof.Impl.Pw.Harden
import Sylvanite.Proof.Math.Passwords.Thief
import Sylvanite.Proof.Impl.Pw.PlaySim
/-! The code games of Spec/Code/Pw/HardenPlay follow the games of Spec/Passwords/HardenGame. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.HardenPlay
open Sylvanite.Pw Sylvanite.Pw.Harden

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

theorem lt32 {b : Bytes} (h : b.length < 2 ^ 20) : b.length < 2 ^ 32 := h.trans (by norm_num)
theorem small_str {b : Bytes} (h : b.length < 2 ^ 20) : Small (str b).val := (length_str (lt32 h)).trans_lt h
theorem web_agrees {c : Cfg} (hc : okCfg c) {keys : List (Key K)} (hk : ∀ k ∈ keys, k.1.length < 2 ^ 20) :
    AgreesE H.ans WebIs (web c keys) (c.web keys) := fun h => by
  obtain ⟨⟨ht, hd⟩, ho, h1, h2, h3⟩ : (c.tenant.length < 2 ^ 20 ∧ c.decoy.length < 2 ^ 20) ∧ _ := by
    simpa [okCfg, short] using hc
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (stretch_new_spec (u32 c.stretch.kib) (u32 c.stretch.passes) (u32 c.stretch.lanes))
  rw [u32_val h1, u32_val h2, u32_val h3] at hr
  have e0 : Run.eval (η := η) (stretch.Stretch.new (u32 c.stretch.kib) (u32 c.stretch.passes) (u32 c.stretch.lanes)) =
      pure (if c.stretch.ok then .ok ⟨u32 c.stretch.kib, u32 c.stretch.passes, u32 c.stretch.lanes⟩ else .error .malformed) := by
    funext s; rw [Run.eval, e, Code.value_ok, hr]; split <;> simp_all <;> rfl
  rw [web, e0, Cfg.web]
  by_cases a : c.stretch.ok
  swap
  · exact ⟨.error .malformed, .error .malformed, h, by simp [a]; rfl, by simp [a], rfl⟩
  by_cases b : c.decoy.length = 32
  swap
  · exact ⟨.error .malformed, .error .malformed, h, by simp [a, b]; rfl, by simp [b], rfl⟩
  rcases g : keys[c.key]? with _ | k
  · exact ⟨.error .unknownKey, .error .unknownKey, h, by simp [a, b]; rfl, by simp [a, b], rfl⟩
  refine ⟨.ok _, .ok _, h, by simp [a, b]; rfl, by simp [a, b]; rfl, bV_buf (lt32 ht), ?_, ?_, bV_buf (lt32 hd),
    (length_buf (lt32 hd)).trans_lt hd⟩
  · have := List.length_filterMap_le (keys[·]?) c.older
    rw [vecOf_val (by simp; omega)]
    refine keysV_named (l := k :: _) fun x hx => lt32 (hk x ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_of_getElem? g
    · obtain ⟨i, -, e⟩ := List.mem_filterMap.1 hx
      exact List.mem_of_getElem? e
  · simp only [stretchV, u32_val h1, u32_val h2, u32_val h3]

/-- A first message and the call in progress. -/
def Began {β β'} (R : β → β' → Prop) (a : Buf × harden.Waiting St × β) (b : Bytes × Waiting St × β') : Prop :=
  b.1 = bV a.1 ∧ b.2.1 = waitingV a.2.1 ∧ WaitingWf a.2.1 ∧ long b.1 ∧ R a.2.2 b.2.2
def Secret (a : Buf) (b : Bytes) : Prop := b = bV a ∧ a.length = 32

variable {w : harden.Web K} {v : Web K} (hw : WebIs w v)
include hw
theorem enrol_agrees {account pw secret : Bytes} (ha : account.length < 2 ^ 20) (hp : pw.length < 2 ^ 20)
    (hs : secret.length = 32) :
    AgreesE H.ans (Began Secret) (enrol I w account pw secret) (Harden.enrol H.shape v account pw (some secret)) := by
  have l : secret.length < 2 ^ 32 := by omega
  have := AgreesE.call fun h => enrol_spec H hw h (str account) (str pw) (some (buf secret)) (small_str ha) (small_str hp)
    (by rintro _ ⟨⟩; exact (length_buf l).trans hs)
  simp only [sV_str (lt32 ha), sV_str (lt32 hp), Option.map_some, bV_buf l] at this
  exact this.mono fun a b ⟨e, x, y, z⟩ => e ▸ ⟨rfl, rfl, x, by simpa [long, bV, bytesV] using z, rfl, y⟩

theorem verify_agrees {account pw : Bytes} {record : Option Bytes} (ha : account.length < 2 ^ 20)
    (hp : pw.length < 2 ^ 20) (hr : ∀ r ∈ record, r.length < 2 ^ 20) :
    AgreesE H.ans (Began Eq) (verify I w account pw record) (Harden.verify H.shape v account pw record) := by
  have := AgreesE.call fun h => verify_spec H hw h (str account) (str pw) (record.map str) (small_str ha) (small_str hp)
  have e : (record.map str).map sV = record := by
    cases record with
    | none => rfl
    | some r => exact congrArg some (sV_str (lt32 (hr r rfl)))
  simp only [sV_str (lt32 ha), sV_str (lt32 hp), e] at this
  exact this.mono fun a b ⟨e, x, z⟩ => e ▸ ⟨rfl, rfl, x, by simpa [long, bV, bytesV] using z, rfl⟩

theorem rekey_agrees {o} (ho : OpenedWf o) :
    AgreesE H.ans (Began Secret) (rekey I w o) (Harden.rekey H.shape v (openedV o)) :=
  (AgreesE.call fun h => rekey_spec H hw h o ho).mono fun a b ⟨e, x, y, z⟩ =>
    e ▸ ⟨rfl, rfl, x, by simpa [long, bV, bytesV] using z, rfl, y⟩
omit hw

theorem enrolled_agrees {p : harden.Waiting St} (hp : WaitingWf p) {secret : Buf} (hs : secret.length = 32)
    {resp : Bytes} (hr : long resp) : AgreesE H.ans (fun a b => a = b ∧ a.length < 2 ^ 20) (enrolled I p secret resp)
      (Harden.enrolled (waitingV p) (bV secret) resp) := by
  have := AgreesE.call fun h => enrolled_spec H h p secret.deref (str resp) hp (by simp at hs ⊢; simp [Small, hs])
  rw [sV_str (hr.trans (by norm_num)), show sV secret.deref = bV secret by simp] at this
  rw [enrolled, ← bind_pure_comp, ← bind_pure (Harden.enrolled ..)]
  refine this.bind fun a b ⟨e, x⟩ => .pure ⟨e.symm, ?_⟩
  simp [bV, bytesV] at x hs ⊢; omega

theorem verified_agrees {p : harden.Waiting St} (hp : WaitingWf p) (stale) {resp : Bytes} (hr : long resp) :
    AgreesE H.ans (fun a b => b = openedV a ∧ OpenedWf a) (verified I p stale resp)
      (Harden.verified (waitingV p) stale resp) := by
  have := AgreesE.call fun h => verified_spec H h p stale (str resp) hp
  rwa [sV_str (hr.trans (by norm_num))] at this

/-! ### The service is malicious -/

def JobWf (j : Job St) : Prop := WaitingWf j.p ∧ ∀ x ∈ j.kind.getLeft?, x.length = 32

structure ShopOf (s : Shop K St) (s' : Harden.Shop K St) : Prop where
  eq : s' = s.view
  keys : ∀ k ∈ s.book.keys, k.1.length < 2 ^ 20
  jobs : ∀ j, some j ∈ s.jobs → JobWf j
  opened : ∀ o ∈ s.opened, OpenedWf o.1

def jobV (j : Job St) : Harden.Job St := ⟨waitingV j.p, j.pw, j.kind.map bV id⟩

theorem begin_agrees {s : Shop K St} {s'} (hs : ShopOf s s') {c} (hc : okCfg c) {f f'}
    (hf : ∀ w v, WebIs w v → AgreesE H.ans (fun a b => b = (bV a.1, jobV a.2) ∧ JobWf a.2) (f w) (f' v)) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ ShopOf a.2 b.2) (s.begin c f) (s'.begin c f') := by
  obtain ⟨rfl, h1, h2, h3⟩ := hs
  refine Agrees.map ((web_agrees H hc h1).bind hf) ?_
  rintro (e | a) (e' | b) x
  · cases x; exact ⟨rfl, by simp [Shop.view, Except.toOption], h1, by simpa [Except.toOption] using h2, h3⟩
  · exact x.elim
  · exact x.elim
  · obtain ⟨rfl, y⟩ := x
    refine ⟨rfl, by simp [Shop.view, Except.toOption, jobV], h1, fun j hj => ?_, h3⟩
    simp only [Except.toOption, List.mem_append, Option.map_some, List.mem_singleton, Option.some.injEq] at hj
    rcases hj with hj | rfl
    exacts [h2 j hj, y]

/-- A record that a call makes is short. -/
def Made : ∀ q : Rogue, Shop K St → q.Ans → Prop
  | .finish .., _, r => ∀ x, r = .ok x → x.length < 2 ^ 20
  | _, _, _ => True

theorem shop_agrees (q) (hq : okRogue q) {s : Shop K St} {s'} (hs : ShopOf s s') :
    Agrees H.ans (fun a b => (a.1 = b.1 ∧ ShopOf a.2 b.2) ∧ Made q s a.1) (s.step I H.ans q) (s'.step H.shape q) := by
  cases q with
  | load pk kref =>
    obtain ⟨rfl, h1, h2, h3⟩ := hs
    refine (Agrees.ask _).map ?_
    rintro k _ rfl
    refine ⟨⟨rfl, rfl, fun x hx => ?_, h2, h3⟩, trivial⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact hq _ (by simp)
  | enrol c account pw secret =>
    refine (begin_agrees H hs hq.1 fun w v hw => ?_).mono fun _ _ x => ⟨x, trivial⟩
    by_cases e : secret.length = 32
    · simp only [e, ne_eq, not_true, if_false, decide_true, Pw.check, if_true, pure_bind]
      refine (enrol_agrees H hw (hq.2 _ (by simp)) (hq.2 _ (by simp)) e).bind ?_
      rintro ⟨m, p, x⟩ ⟨_, _, _⟩ ⟨rfl, rfl, a, -, rfl, b⟩
      exact .pure ⟨rfl, a, by rintro _ ⟨⟩; exact b⟩
    · simp only [e, ne_eq, not_false_iff, if_true, decide_false, Pw.check]
      exact .throw _
  | verify c account pw record =>
    refine (begin_agrees H hs hq.1 fun w v hw => ?_).mono fun _ _ x => ⟨x, trivial⟩
    refine (verify_agrees H hw (hq.2 _ (by simp)) (hq.2 _ (by simp)) fun r hr => hq.2 _ (by simp [show record = some r from hr])).bind ?_
    rintro ⟨m, p, x⟩ ⟨_, _, _⟩ ⟨rfl, rfl, a, -, rfl⟩
    exact .pure ⟨rfl, a, by simp⟩
  | rekey c i =>
    refine (begin_agrees H hs hq fun w v hw => ?_).mono fun _ _ x => ⟨x, trivial⟩
    obtain ⟨rfl, h1, h2, h3⟩ := hs
    simp only [Shop.view, List.getElem?_map]
    rcases g : s.opened[i]? with _ | ⟨o, pw⟩
    · exact .throw _
    refine (rekey_agrees H hw (h3 _ (List.mem_of_getElem? g))).bind ?_
    rintro ⟨m, p, x⟩ ⟨_, _, _⟩ ⟨rfl, rfl, a, -, rfl, b⟩
    exact .pure ⟨rfl, a, by rintro _ ⟨⟩; exact b⟩
  | finish j resp =>
    obtain ⟨rfl, h1, h2, h3⟩ := hs
    have set : ∀ x, some x ∈ s.jobs.set j none → JobWf x := fun x hx =>
      h2 x ((List.mem_or_eq_of_mem_set hx).resolve_right (by simp))
    simp only [Shop.step, Harden.Shop.step, Shop.view, List.getElem?_map]
    rcases g : s.jobs[j]? with _ | _ | ⟨p, pw, secret | ⟨record, stale⟩⟩
    · exact .pure ⟨⟨rfl, rfl, h1, h2, h3⟩, by simp [Made]⟩
    · exact .pure ⟨⟨rfl, rfl, h1, h2, h3⟩, by simp [Made]⟩
    · have wf := h2 _ (List.mem_of_getElem? g)
      refine Agrees.map (enrolled_agrees H wf.1 (wf.2 _ rfl) hq) ?_
      rintro (e | a) (e' | b) x
      · cases x; exact ⟨⟨rfl, by simp [Shop.view, List.map_set, Except.toOption], h1, set, h3⟩, by simp [Made]⟩
      · exact x.elim
      · exact x.elim
      · obtain ⟨rfl, y⟩ := x
        exact ⟨⟨rfl, by simp [Shop.view, List.map_set, waitingV], h1, set, h3⟩, by simpa [Made] using y⟩
    · have wf := h2 _ (List.mem_of_getElem? g)
      refine Agrees.map (verified_agrees H wf.1 stale hq) ?_
      rintro (e | a) (e' | b) x
      · cases x; exact ⟨⟨rfl, by simp [Shop.view, List.map_set, waitingV], h1, set, h3⟩, by simp [Made]⟩
      · exact x.elim
      · exact x.elim
      · obtain ⟨rfl, y⟩ := x
        refine ⟨⟨rfl, by simp [Shop.view, List.map_set, waitingV, openedV], h1, set, fun o ho => ?_⟩, ?_⟩
        · rcases List.mem_append.1 ho with ho | ho
          exacts [h3 o ho, List.mem_singleton.1 ho ▸ y]
        · have := y.secret
          rintro _ ⟨⟩; simp [bV, bytesV] at this ⊢; omega

/-! ### Obliviousness -/

def okSides (v : Sides) : Prop := short [v.1.1, v.1.2]

structure BackOf (s : Back K St) (s' : Harden.Back K St) : Prop where
  eq : s' = { s.book with shop := s'.shop }
  shop : ShopOf s.shop s'.shop
  decoy : s.book.decoy.length = 32
  jobs : ∀ j ∈ s.book.jobs, okSides j.1
  opened : ∀ v ∈ s.book.opened, okSides v
  stored : ∀ r ∈ s.book.stored, r.1.length < 2 ^ 20 ∧ okSides r.2

theorem pick_short {b} {x : Bytes × Bytes} (h1 : x.1.length < 2 ^ 20) (h2 : x.2.length < 2 ^ 20) :
    (Harden.Back.pick b x).length < 2 ^ 20 := by cases b <;> assumption

theorem okCfg_decoy {c : Cfg} (h : okCfg c) {d : Bytes} (hd : d.length = 32) : okCfg { c with decoy := d } :=
  ⟨by simpa [short, hd] using h.1 c.tenant (by simp), h.2⟩

theorem back_begin {s : Back K St} {s'} (hs : BackOf s s') (q : Cfg → Rogue) (c v e) (h)
    (hq : okRogue (q { c with decoy := s.book.decoy })) (hv : okSides v) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ BackOf a.2 b.2) (s.begin I H.ans q c v e h) (s'.begin H.shape q c v e h) := by
  obtain ⟨sh, rfl⟩ : ∃ sh, s' = { s.book with shop := sh } := ⟨_, hs.eq⟩
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hs
  refine (shop_agrees H _ hq h1).map fun a b ⟨⟨x, y⟩, _⟩ => ⟨by rw [x], rfl, y, h2, fun j hj => ?_, h4, h5⟩
  rcases List.mem_append.1 hj with hj | hj
  exacts [h3 j hj, List.mem_singleton.1 hj ▸ hv]

theorem back_agrees (b : Bool) (q) {s : Back K St} {s'} (hq : (oblivious I H.ans b).small q) (hs : BackOf s s') :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ BackOf a.2 b.2) (s.step I H.ans b q) (s'.step H.shape b q) := by
  obtain ⟨sh, rfl⟩ : ∃ sh, s' = { s.book with shop := sh } := ⟨_, hs.eq⟩
  have ⟨_, h1, h2, h3, h4, h5⟩ := hs
  have no {q : Blind} (x : q.Ans) : Agrees H.ans (fun a b => a.1 = b.1 ∧ BackOf a.2 b.2)
    (pure (x, s)) (pure (x, { s.book with shop := sh })) := .pure ⟨rfl, hs⟩
  rcases q with ⟨pk, kref⟩ | ⟨c, a, pw, secret⟩ | ⟨c, i | a, pw⟩ | ⟨c, i⟩ | ⟨j, resp⟩ <;>
    simp only [oblivious, Harden.oblivious, Back.step, Harden.Back.step] at hq ⊢
  · exact (shop_agrees H (.load pk kref) hq h1).map fun a b ⟨⟨x, y⟩, _⟩ => ⟨x, rfl, y, h2, h3, h4, h5⟩
  · split
    · exact no _
    simp only [short, List.forall_mem_cons] at hq
    refine back_begin H hs _ _ _ _ _ ⟨okCfg_decoy hq.1 h2, ?_⟩ (by simpa [okSides, short] using ⟨hq.2.1, hq.2.2.1⟩)
    simpa [short] using ⟨pick_short hq.2.1 hq.2.2.1, pick_short hq.2.2.2.1 hq.2.2.2.2.1⟩
  · rcases g : s.book.stored[i]? with _ | ⟨r, a, e⟩
    · exact no _
    have := h5 _ (List.mem_of_getElem? g)
    dsimp only; split
    · exact no _
    simp only [short, okSides, List.forall_mem_cons] at hq this
    refine back_begin H hs _ _ _ _ _ ⟨okCfg_decoy hq.1 h2, ?_⟩ (by simpa [okSides, short] using ⟨this.2.1, this.2.2.1⟩)
    simpa [short] using ⟨pick_short this.2.1 this.2.2.1, pick_short hq.2.1.1 hq.2.1.2.1, this.1⟩
  · split
    · exact no _
    have ha := hq.2.2 a rfl
    simp only [short, List.forall_mem_cons] at hq ha
    refine back_begin H (by exact ⟨rfl, h1, h2, h3, h4, h5⟩) _ _ _ _ _ ?_ ?_
    swap
    · simpa [okSides, short] using ⟨ha.1, ha.2.1⟩
    refine ⟨okCfg_decoy hq.1 h2, ?_⟩
    simpa [short] using ⟨pick_short ha.1 ha.2.1, pick_short hq.2.1.1 hq.2.1.2.1⟩
  · rcases g : s.book.opened[i]? with _ | v
    · exact no _
    rw [Option.elim_some, Option.elim_some]
    refine back_begin H hs _ _ _ _ _ ?_ (h4 _ (List.mem_of_getElem? g))
    exact okCfg_decoy hq h2
  · refine (shop_agrees H (.finish j resp) hq h1).map ?_
    rintro ⟨r, t⟩ ⟨_, t'⟩ ⟨⟨rfl, y⟩, z⟩
    refine ⟨rfl, ?_⟩
    rcases r with _ | r
    · exact ⟨rfl, y, h2, h3, h4, h5⟩
    rcases g : s.book.jobs[j]? with _ | ⟨v, _ | _⟩
    · exact ⟨rfl, y, h2, h3, h4, h5⟩
    all_goals have := h3 _ (List.mem_of_getElem? g)
    · refine ⟨rfl, y, h2, h3, fun x hx => ?_, h5⟩
      rcases List.mem_append.1 hx with hx | hx
      exacts [h4 x hx, List.mem_singleton.1 hx ▸ this]
    · refine ⟨rfl, y, h2, h3, h4, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      exacts [h5 x hx, List.mem_singleton.1 hx ▸ ⟨z r rfl, this⟩]

theorem oblivious_follows (b : Bool) : Follows H.ans (oblivious I H.ans b) (Harden.oblivious H.shape b) BackOf where
  init := by
    refine Agrees.map (R := fun a d => d = (a.toOption.map bV).getD [] ∧ d.length = 32) (fun h => ?_)
      fun a d ⟨x, y⟩ => ⟨by rw [x], ⟨rfl, by simp, by simp, by simp⟩, x ▸ y, by simp, by simp, by simp⟩
    obtain ⟨⟨r, h'⟩, e, v, rfl, g1, g2⟩ := WP.spec_imp_exists (H.rand h 32#usize (by simp))
    refine ⟨.ok v, bV v, h', by simp only [Run.call, e, Code.value_ok]; rfl, congrArg some g2.symm, rfl, ?_⟩
    simpa [bV, bytesV] using g1
  step q _ _ hq hs := .det (back_agrees H b q hq hs)
  tick _ _ _ h := h
  judge _ _ _ _ := rfl

end Sylvanite.Impl.Pw.HardenPlay
