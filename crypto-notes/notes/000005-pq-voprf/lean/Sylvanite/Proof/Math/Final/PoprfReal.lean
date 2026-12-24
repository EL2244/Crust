import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.Early
/-! From the servers with simulated clients to the first hybrid world, and the zero event. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α β σ G : Type} {RG : G → Type}

/-- Hash queries are passed on. -/
def passing (h : ∀ q, σ → Comp Q R (RG q × σ)) : ∀ q : Q ⊕ G, σ → Comp Q R (SumR R RG q × σ)
  | .inl q, s => (·, s) <$> ask q
  | .inr q, s => h q s

theorem serve_expose (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    serve (passing h) (expose A) s = serve h A s := by
  unfold serve expose
  rw [sim_subst]; congr 1; funext q s
  rcases q with (q | q) | q
  · rfl
  · rfl
  · exact sim_ask ..

/-- Every result under `H` satisfies `P`. -/
def Always (H : ∀ q, R q) (c : Comp Q R α) (P : α → Prop) : Prop := ∀ a, May H c a → P a

section
variable {H : ∀ q, R q} {P : β → Prop}
theorem Always.pure {b : β} (h : P b) : Always H (.pure b) P := fun a ha => by
  obtain rfl : a = b := by simpa using ha
  exact h
theorem Always.pure' {b : β} (h : P b) : Always H (Pure.pure b) P := .pure h
theorem Always.bind {c : Comp Q R α} {f : α → Comp Q R β} (h : ∀ a, Always H (f a) P) :
    Always H (c >>= f) P := fun b hb => by
  simp only [May, eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨a, -, hb⟩ := hb; exact h a b hb
theorem Always.ite {c : Prop} {_ : Decidable c} {a b : Comp Q R β} (h : c → Always H a P)
    (h' : ¬ c → Always H b P) : Always H (if c then a else b) P := by
  split; exacts [h ‹_›, h' ‹_›]
theorem Always.map {c : Comp Q R α} {f : α → β} (h : ∀ a, P (f a)) : Always H (f <$> c) P :=
  .bind fun a => .pure (h a)
end

theorem lift_bind0 {α' β' : Type} {Φ : α → β → Prop} {Ψ : α' → β' → Prop} {p p'} {k : α → PMF α'}
    {k' : β → PMF β'} (h : Lift Φ 0 p p')
    (hk : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b → Lift Ψ 0 (k a) (k' b)) :
    Lift Ψ 0 (p.bind k) (p'.bind k') := by simpa using h.bind hk

namespace Scheme
variable (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim)

/-- The simulated Finalize with at most `n` outputs. -/
def capFin (exact : Bool) (n : Option ℕ) (s : (S.CK × Bytes × List Bytes) × X.St) (resp : Bytes) :
    Comp Q R ((Leak × Option (List Bytes)) × (S.CK × Bytes × List Bytes) × X.St) := do
  let ((l, d), st) ← X.finish s.2 resp
  let some d := d | pure ((l, none), s.1, st)
  let out ← (n.elim id List.take (s.1.2.2.zip d)).mapM fun xd =>
    (·.getD []) <$> X.fn s.1.1 (if exact then X.one else xd.2) s.1.2.1 xd.1
  pure ((l, some out), s.1, st)

/-- `S.fresh.simulated X exact`, computing at most `n` outputs per session. -/
@[reducible] noncomputable def capped (exact : Bool) (n : Option ℕ) : Scheme Q R Leak :=
  { S with
    St := (S.CK × Bytes × List Bytes) × X.St
    derive := fun _ _ => coin S.seed
    blind := fun ck t xs => Prod.map id (Option.map fun o => (o.1, (ck, t, xs), o.2)) <$>
      X.start ck t (xs.map List.length)
    finalize := S.capFin X exact n }

theorem capped_none (exact) : S.capped X exact none = S.fresh.simulated { X with } exact := by
  unfold capped simulated fresh; dsimp only; congr 1; funext ⟨a, st⟩ resp; unfold capFin; dsimp only; congr 1
  funext ⟨⟨l, d⟩, st⟩; cases d <;> rfl

/-- The points at which a call may show or test an output. -/
def marks : Srv → List Triple
  | .value i t x => [(i, t, x)]
  | .check i t x _ => [(i, t, x)]
  | .session i t xs true => (xs.take S.nOut).map (i, t, ·)
  | _ => []

noncomputable def marking (exact n) (q : Srv) (s : (S.capped X exact n).Servers × List Triple) :
    Comp Q R (q.Ans Leak × ((S.capped X exact n).Servers × List Triple)) :=
  (fun o => (o.1, o.2, S.marks q ++ s.2)) <$> (S.capped X exact n).servers q s.1

/-- Honest keys load under their reference. -/
def Loads (H : ∀ q, R q) : Prop := ∀ sk pk, S.Honest H sk pk →
  ∃ l ck, Gives H (S.validate pk (some (S.ref sk))) (l, some ck) ∧ S.cref ck = S.ref sk

variable {S L X} {H : ∀ q, R q}

def Zero (H : ∀ q, R q) (w : S.World X) : Prop :=
  ∃ p ∈ w.claims, ∃ k, w.keys.getD p.1 none = some k ∧ Gives H (L.point k.1 p.2.1 p.2.2) none

def Allowed (H : ∀ q, R q) (sk : S.SK) (p : Triple) : Prop :=
  ∃ l, Gives H (L.permit (S.ref sk) p.2.1 p.2.2.length) (l, true)

def ZeroL (H : ∀ q, R q) (keys : List (Option (S.SK × Bytes))) (tr : List Triple) : Prop :=
  ∃ p ∈ tr, ∃ k, keys.getD p.1 none = some k ∧ S.Honest H k.1 k.2 ∧ Allowed (L := L) H k.1 p ∧
    Gives H (L.point k.1 p.2.1 p.2.2) none

theorem getD_append {γ} {l l' : List (Option γ)} {i a} (h : l.getD i none = some a) :
    (l ++ l').getD i none = some a := by
  have : i < l.length := by
    by_contra hi; rw [List.getD_eq_default _ _ (by omega)] at h; cases h
  rwa [List.getD_append _ _ _ _ this]

theorem Zero.mono {w w' : S.World X} (h : Zero (L := L) H w) (hk : w.keys <+: w'.keys)
    (hc : w.claims ⊆ w'.claims) : Zero (L := L) H w' := by
  obtain ⟨p, hp, k, h1, h2⟩ := h
  obtain ⟨l, e⟩ := hk
  exact ⟨p, hc hp, k, e ▸ getD_append h1, h2⟩

theorem onW_always {γ} {w : S.World X} {i} {d : γ} {k} {P : γ × S.World X → Prop} (h0 : P (d, w))
    (h : ∀ a, Always H (k a) P) : Always H (S.onW w i d k) P := by
  unfold onW; cases w.keys.getD i none
  exacts [.pure h0, h _]

theorem hashW_keeps (c : S.Cfg) (q) (w : S.World X) : Always H (S.hashW L X c q w) fun o =>
    o.2.keys = w.keys ∧ o.2.claims = w.claims ∧ o.2.labels = w.labels ∧ o.2.sessions = w.sessions ∧
      (c.mode = .real → o.1 = H q) := by
  have h0 : ∀ {γ} (f : R q → Comp Q R γ) P, Always H (f (H q)) P → Always H (ask q >>= f) P :=
    fun f P h => by simpa [Always, May] using h
  have h1 : Always H ((·, w) <$> ask q) fun o : R q × S.World X =>
      o.2.keys = w.keys ∧ o.2.claims = w.claims ∧ o.2.labels = w.labels ∧
      o.2.sessions = w.sessions ∧ (c.mode = .real → o.1 = H q) :=
    h0 _ _ (.pure ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩)
  unfold hashW
  split; swap; exact h1
  split; swap; exact h1
  refine .bind fun o => ?_
  split; swap; exact h1
  extract_lets jp
  suffices ∀ y, Always H (jp y) fun o => o.2.keys = w.keys ∧ o.2.claims = w.claims ∧
      o.2.labels = w.labels ∧ o.2.sessions = w.sessions ∧ (c.mode = .real → o.1 = H q) by
    split <;> exact .bind this
  intro y
  refine h0 _ _ ?_
  extract_lets same s'
  refine .ite (fun _ => .pure ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩) fun _ => ?_
  split
  exact .ite (fun _ => .pure ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩) fun h =>
    .map fun _ => ⟨rfl, rfl, rfl, rfl, fun e => absurd (.inl e) h⟩

theorem callW_grows (c : S.Cfg) (q) (w : S.World X) : Always H (S.callW L X c q w)
    fun o => w.keys <+: o.2.keys ∧ w.claims ⊆ o.2.claims := by
  cases q <;> rw [callW] <;>
    repeat' first
      | with_reducible exact ⟨List.prefix_refl _, List.Subset.refl _⟩
      | with_reducible exact ⟨List.prefix_append _ _, List.Subset.refl _⟩
      | with_reducible exact ⟨List.prefix_refl _, List.subset_append_right _ _⟩
      | with_reducible exact ⟨List.prefix_refl _, List.subset_cons_self _ _⟩
      | (with_reducible refine onW_always ?_ fun _ => ?_)
      | (with_reducible refine Always.pure' ?_) | (with_reducible refine Always.map fun _ => ?_)
      | (with_reducible refine Always.bind fun _ => ?_) | split

theorem stepW_grows (c : S.Cfg) (q) (w : S.World X) : Always H (S.stepW L X c q w)
    fun o => w.keys <+: o.2.keys ∧ w.claims ⊆ o.2.claims := by
  rcases q with q | q <;> intro o ho
  · have := hashW_keeps c q w o ho
    exact ⟨this.1 ▸ List.prefix_refl _, this.2.1 ▸ List.Subset.refl _⟩
  · simp only [stepW, May, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    exact callW_grows c q w a ha

theorem onKey_always {S : Scheme Q R Leak} {γ} {s : S.Servers} {i} {d : γ} {k} :
    Always H (S.onKey s i d k) fun o => o.2 = s := by
  unfold onKey; split
  exacts [.map fun _ => rfl, .pure rfl]

theorem servers_keys (S : Scheme Q R Leak) (q) (s : S.Servers) : Always H (S.servers q s)
    fun o => ∃ l, o.2.keys = s.keys ++ l ∧ l.length ≤ q.wKey := by
  have h0 : ∀ {γ i} {d : γ} {k}, Always H (S.onKey s i d k)
      fun o => ∃ l, o.2.keys = s.keys ++ l ∧ l.length ≤ 0 :=
    fun o ho => ⟨[], by simp [onKey_always o ho], le_rfl⟩
  cases q with
  | key src =>
    have : Always H (S.newSeed src s) fun o => o.2.keys = s.keys := by
      unfold newSeed
      repeat' first
        | rfl | (with_reducible refine Always.pure' ?_) | (with_reducible refine Always.map fun _ => ?_)
        | (with_reducible refine Always.bind fun _ => ?_) | split
    intro o ho
    simp only [servers, May, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    rw [← this a ha]
    revert o
    change Always H _ _
    repeat' first
      | with_reducible exact ⟨_, rfl, le_rfl⟩ | (with_reducible refine Always.pure' ?_)
      | (with_reducible refine Always.bind fun _ => ?_) | split
  | start i t xs =>
    intro o ho
    simp only [servers, May, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    obtain rfl : o = _ := by simpa using ho
    exact h0 a ha
  | finish j r =>
    rw [servers]; split
    exacts [.map fun _ => ⟨[], by simp, le_rfl⟩, .pure ⟨[], by simp, le_rfl⟩]
  | _ => rw [servers]; exact h0

theorem gives_inj {γ} {c : Comp Q R γ} {a b} (h : Gives H c a) (h' : May H c b) : b = a := by
  simpa [May, show c.eval H = _ from h] using h'

theorem Gives.may {γ} {c : Comp Q R γ} {a} (h : Gives H c a) : May H c a := by
  simp [May, show c.eval H = _ from h]

/-- The output at a point, or the empty string. -/
def Val (H : ∀ q, R q) (sk : S.SK) (t x y : Bytes) : Prop :=
  ∃ o, Gives H (L.point sk t x) o ∧ y = (o.map fun q => L.out q (H q)).getD []

theorem valW_real {c : S.Cfg} (hc : c.mode = .real) {K p f k} (hk : K.getD p.1 none = some k) {q}
    (h : Gives H (L.point k.1 p.2.1 p.2.2) (some q)) :
    Gives H (S.valW L c K p f) (L.out q (H q), f) := by
  unfold Gives valW; rw [hk]
  simp [ show Comp.eval H _ = _ from h, hc]

theorem valsW_real (hL : S.LastLaws L H) {c : S.Cfg} (hc : c.mode = .real) {K i t k}
    (hk : K.getD i none = some k) (xs f) : Always H (S.valsW L c K i t xs f) fun o =>
      (∃ x ∈ xs, Gives H (L.point k.1 t x) none) ∨
        List.Forall₂ (Val (L := L) H k.1 t) xs o.1 := by
  induction xs generalizing f with
  | nil => exact .pure (.inr .nil)
  | cons x xs ih =>
    obtain ⟨_ | q, h, -⟩ := hL.point k.1 t x
    · exact fun _ _ => .inl ⟨x, by simp, h⟩
    intro o ho
    simp only [valsW, May, eval_bind, show Comp.eval H _ = _ from valW_real (p := (i, t, x)) hc hk h,
      PMF.pure_bind, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    rcases ih f a ha with ⟨y, hy, e⟩ | e
    exacts [.inl ⟨y, by simp [hy], e⟩, .inr (.cons ⟨_, h, rfl⟩ e)]

theorem outs_val (hL : S.LastLaws L H) {sk t} {g : Bytes → X.Dev → Comp Q R (Option Bytes)}
    (xs : List Bytes) (d : List X.Dev) (hd : d.length = xs.length)
    (h : ∀ a ∈ d, ∀ x, (g x a).eval H = ((S.evaluate sk t x).eval H).map Prod.snd) :
    Always H ((xs.zip d).mapM fun xd => (·.getD []) <$> g xd.1 xd.2)
      (List.Forall₂ (Val (L := L) H sk t) xs) := by
  induction xs generalizing d with
  | nil => exact .pure .nil
  | cons x xs ih =>
    obtain _ | ⟨a, d⟩ := d
    · cases hd
    obtain ⟨o, h1, -, l, -, -, h2, -⟩ := hL.point sk t x
    intro y hy
    simp only [List.zip_cons_cons, List.mapM_cons, May, eval_bind, eval_map, h a (by simp) x,
      show Comp.eval H _ = _ from h2, PMF.pure_map, PMF.pure_bind, PMF.mem_support_bind_iff,
      pure_def, eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨ys, hys, rfl⟩ := hy
    exact .cons ⟨o, h1, rfl⟩ (ih d (by simpa using hd) (fun b hb => h b (by simp [hb])) ys hys)

theorem val_unique {sk t xs ys ys'} (h : List.Forall₂ (Val (L := L) H sk t) xs ys)
    (h' : List.Forall₂ (Val (L := L) H sk t) xs ys') : ys = ys' := by
  induction h generalizing ys' with
  | nil => cases h'; rfl
  | cons a _ ih =>
    cases h' with
    | cons b h' =>
      obtain ⟨o, e, rfl⟩ := a
      obtain ⟨o', e', rfl⟩ := b
      rw [gives_inj e (Gives.may e'), ih h']

structure Rel (H : ∀ q, R q) (P : Prop) {exact n}
    (s : (S.capped X exact n).Servers × List Triple) (w : S.World X) : Prop where
  keys : s.1.keys = w.keys.map (·.map fun k => (k.1, k.2.1))
  labels : s.1.labels = w.labels
  sessions : s.1.sessions.map (·.map Prod.snd) = w.sessions
  honest : ∀ k, some k ∈ w.keys → S.Honest H k.1 k.2.1
  claims : P → ∀ p ∈ w.claims, p ∈ s.2 ∧
    ∃ k, w.keys.getD p.1 none = some k ∧ Allowed (L := L) H k.1 p

variable {P : Prop} {exact : Bool} {n : Option ℕ} {s : (S.capped X exact n).Servers × List Triple}
  {w : S.World X}

theorem Rel.more (h : Rel (L := L) H P s w) {tr : List Triple} {w' : S.World X} {new : List Triple}
    (e1 : w'.keys = w.keys) (e2 : w'.labels = w.labels) (e3 : w'.sessions = w.sessions)
    (e4 : w'.claims = new ++ w.claims) (hn : P → ∀ p ∈ new, p ∈ tr ∧
      ∃ k, w.keys.getD p.1 none = some k ∧ Allowed (L := L) H k.1 p) :
    Rel (L := L) H P (s.1, tr ++ s.2) w' where
  keys := e1 ▸ h.keys
  labels := e2 ▸ h.labels
  sessions := e3 ▸ h.sessions
  honest := e1 ▸ h.honest
  claims hP p hp := by
    rw [e4, List.mem_append] at hp
    rw [e1]
    rcases hp with hp | hp
    · exact ⟨List.mem_append_left _ (hn hP p hp).1, (hn hP p hp).2⟩
    · exact ⟨List.mem_append_right _ (h.claims hP p hp).1, (h.claims hP p hp).2⟩

theorem Rel.same (h : Rel (L := L) H P s w) {tr : List Triple} {w' : S.World X}
    (e1 : w'.keys = w.keys) (e2 : w'.labels = w.labels) (e3 : w'.sessions = w.sessions)
    (e4 : w'.claims = w.claims) : Rel (L := L) H P (s.1, tr ++ s.2) w' :=
  h.more (new := []) e1 e2 e3 e4 (by simp)

theorem Rel.onKey (h : Rel (L := L) H P s w) {γ} (i) (d : γ) (c) :
    (S.capped X exact n).onKey s.1 i d c =
      (w.keys.getD i none).elim (.pure (d, s.1)) fun k => (·, s.1) <$> c k.1 k.2.1 := by
  unfold Scheme.onKey
  rw [h.keys, List.getElem?_map, List.getD_eq_getElem?_getD]
  rcases w.keys[i]? with _ | _ | k <;> rfl

theorem mem_of_getD {γ} {l : List (Option γ)} {i a} (h : l.getD i none = some a) : some a ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => simp [e] at h
  | some b => rw [e] at h; exact h ▸ List.mem_of_getElem? e

theorem request_eq (k : S.Key) (t xs) : (S.capped X exact n).request k.1 k.2.1 t xs =
    S.validate k.2.1 (some (S.ref k.1)) >>= fun o => o.2.elim (.pure ([o.1], none)) fun ck =>
      (fun r => ([o.1, r.1], r.2.map fun a => (a.1, (ck, t, xs), a.2))) <$>
        X.start ck t (xs.map List.length) := by
  unfold request
  refine congrArg _ (funext fun ⟨l, o⟩ => ?_)
  cases o
  · rfl
  · exact (Functor.map_map ..)

theorem requestW_eq (k : S.Key) (t lens) : S.requestW X k t lens =
    S.validate k.2.1 (some (S.ref k.1)) >>= fun o => o.2.elim (.pure ([o.1], none)) fun ck =>
      (fun r => ([o.1, r.1], r.2)) <$> X.start ck t lens := by
  unfold requestW
  refine congrArg _ (funext fun ⟨l, o⟩ => ?_)
  cases o <;> rfl

/-- What both requests have in common. -/
theorem request_lift (k : S.Key) (t xs) : Lift (fun a b => a.1 = b.1 ∧
      a.2.map (fun o => (o.1, o.2.2)) = b.2 ∧ ∀ o, a.2 = some o → o.2.1.2 = (t, xs) ∧
        (∃ l, May H (S.validate k.2.1 (some (S.ref k.1))) (l, some o.2.1.1)) ∧
        ∃ l, May H (X.start o.2.1.1 t (xs.map List.length)) (l, some (o.1, o.2.2))) 0
    (((S.capped X exact n).request k.1 k.2.1 t xs).eval H)
    ((S.requestW X k t (xs.map List.length)).eval H) := by
  rw [request_eq, requestW_eq, eval_bind, eval_bind]
  refine Lift.bind_same _ fun ⟨l, o⟩ ho => ?_
  cases o with
  | none => exact Lift.pure (by simp)
  | some ck =>
    simp only [Option.elim, eval_map]
    refine Lift.of_map _ _ _ fun ⟨l', o'⟩ ho' => ⟨rfl, by cases o' <;> rfl, fun a ha => ?_⟩
    cases o' with
    | none => cases ha
    | some b => cases ha; exact ⟨rfl, ⟨l, ho⟩, l', ho'⟩

abbrev Step (H : ∀ q, R q) (P : Prop) {exact n γ}
    (o : γ × (S.capped X exact n).Servers × List Triple) (o' : γ × S.World X) : Prop :=
  Rel (L := L) H P o.2 o'.2 ∧ (Zero (L := L) H o'.2 ∨ o.1 = o'.1)

theorem finalize_always (a st r) : Lift (fun o o' => o.1.1 = o'.1.1 ∧
      o.1.2.isSome = o'.1.2.isSome ∧ o.2.2 = o'.2 ∧ May H (X.finish st r) o' ∧
      ∀ y, o.1.2 = some y → ∃ d, o'.1.2 = some d ∧
        May H ((n.elim id List.take (a.2.2.zip d)).mapM fun xd =>
          (·.getD []) <$> X.fn a.1 (if exact then X.one else xd.2) a.2.1 xd.1) y) 0
    ((S.capFin X exact n (a, st) r).eval H) ((X.finish st r).eval H) := by
  unfold capFin
  dsimp only
  rw [eval_bind, ← PMF.bind_pure ((X.finish st r).eval H)]
  simp only [PMF.bind_pure]
  nth_rewrite 2 [← PMF.bind_pure ((X.finish st r).eval H)]
  refine Lift.bind_same _ fun ⟨⟨l, d⟩, st'⟩ ho => Lift.of_forall fun o h o' h' => ?_
  obtain rfl : o' = _ := by simpa using h'
  cases d with
  | none => obtain rfl : o = _ := by simpa using h
            exact ⟨rfl, rfl, rfl, ho, by simp⟩
  | some d =>
    simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, ho, fun y' e => ⟨d, rfl, by cases e; exact hy⟩⟩

/-- One call, on both sides. -/
abbrev CallOk (H : ∀ q, R q) (P : Prop) {exact n} (s : (S.capped X exact n).Servers × List Triple)
    (w : S.World X) (q : Srv) : Prop :=
  Lift (fun c b => Step (L := L) H P (c.1, c.2, S.marks q ++ s.2) b) 0
    (((S.capped X exact n).servers q s.1).eval H) ((S.callW L X (S.late L .real) q w).eval H)

theorem Rel.nokey (h : Rel (L := L) H P s w) {γ} {d : γ} {tr} :
    Lift (fun c b => Step (L := L) H P (c.1, c.2, tr ++ s.2) b) 0
      (eval H (Comp.pure (d, s.1))) (eval H (pure (d, w))) :=
  Lift.pure ⟨h.same rfl rfl rfl rfl, .inr rfl⟩

section steps
variable (hL : S.LastLaws L H) (hS : S.SessionLaw X exact H)
  (hP : P → S.StartLaw L X H ∧ S.Loads H) (hn : n = none ∨ n = some S.nOut ∧ P)
  (h : Rel (L := L) H P s w)
include h

theorem ok_key (src) : CallOk (L := L) H P s w (.key src) := by
  unfold CallOk
  have app : ∀ (k : Option S.Key) (s' : (S.capped X exact n).Servers) (w' : S.World X),
      (∀ a, k = some a → S.Honest H a.1 a.2.1) →
      s'.keys = s.1.keys ++ [k.map fun k => (k.1, k.2.1)] → w'.keys = w.keys ++ [k] →
      s'.labels = w'.labels → s'.sessions = s.1.sessions → w'.sessions = w.sessions →
      w'.claims = w.claims → Rel (L := L) H P (s', [] ++ s.2) w' := by
    intro k s' w' hk e1 e2 e3 e4 e5 e6
    refine ⟨by simp [e1, e2, h.keys], e3, by rw [e5, ← h.sessions, ← e4], fun a ha => ?_,
      fun hP p hp => ?_⟩
    · rw [e2, List.mem_append] at ha
      exact ha.elim (h.honest a) fun e => hk a (List.mem_singleton.1 e).symm
    · obtain ⟨a, k, b, c⟩ := h.claims hP p (e6 ▸ hp)
      exact ⟨a, k, e2 ▸ getD_append b, c⟩
  have main : ∀ (s' : (S.capped X exact n).Servers), s'.keys = s.1.keys →
      s'.sessions = s.1.sessions → s'.labels = src.toList ++ w.labels →
      Lift (fun c b => Step (L := L) H P (c.1, c.2, [] ++ s.2) b) 0
        (S.seed.bind fun seed => ((S.keyGen seed).eval H).bind fun o => PMF.pure
          (([o.1], o.2.map fun k => (k.2, S.ref k.1)), { s' with keys := s'.keys ++ [o.2] }))
        (((S.gen L).eval H).bind fun k => PMF.pure
          (([k.1], k.2.map fun k => (k.2.1, S.ref k.1)),
            { w with keys := w.keys ++ [k.2], labels := src.toList ++ w.labels })) := by
    intro s' e1 e2 e3
    simp only [gen, eval_bind, eval_coin, PMF.bind_bind]
    refine Lift.bind_same _ fun seed hs => Lift.bind_same _ fun ⟨l, k⟩ hk => ?_
    cases k with
    | none =>
      simp only [Option.elim, pure_def, eval_pure, PMF.pure_bind]
      exact Lift.pure ⟨app none _ _ (by simp) (by simp [e1]) rfl e3 e2 rfl rfl, .inr rfl⟩
    | some k =>
      simp only [Option.elim, eval_map, PMF.bind_map]
      exact Lift.bind_right fun nm _ => Lift.pure ⟨app (some (k.1, k.2, nm)) _ _
        (fun a e => by cases e; exact ⟨seed, hs, l, hk⟩) (by simp [e1]) rfl e3 e2 rfl rfl, .inr rfl⟩
  rw [servers, callW]
  rcases src with _ | ⟨j, lb⟩
  · simpa [newSeed, late, PMF.bind_map, Function.comp_def, marks] using
      main s.1 rfl rfl h.labels
  · by_cases e : (j, lb) ∈ w.labels
    · simp only [newSeed, h.labels, e, if_true, Option.any_some, decide_true, pure_def, pure_bind']
      exact Lift.pure ⟨app none _ _ (by simp) rfl rfl rfl rfl rfl rfl, .inr rfl⟩
    · simp only [newSeed, h.labels, e, if_false, Option.any_some, decide_false, eval_bind,
        eval_coin, PMF.bind_bind, Bool.false_eq_true]
      refine Lift.bind_left fun m _ => ?_
      simpa [late, PMF.bind_map, Function.comp_def, marks] using
        main { s.1 with masters := m.2, labels := (j, lb) :: w.labels } rfl rfl rfl

theorem ok_corrupt (i) : CallOk (L := L) H P s w (.corrupt i) := by
  unfold CallOk
  rw [servers, callW, h.onKey, onW]
  cases w.keys.getD i none with
  | none => exact h.nokey
  | some k => exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr rfl⟩

theorem ok_upkeep (i) : CallOk (L := L) H P s w (.upkeep i) := by
  unfold CallOk
  rw [servers, callW, h.onKey, onW]
  cases w.keys.getD i none with
  | none => exact h.nokey
  | some k =>
    simp only [Option.elim, eval_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨h.same rfl rfl rfl rfl, .inr rfl⟩

theorem ok_eval (i t r) : CallOk (L := L) H P s w (.eval i t r) := by
  unfold CallOk
  rw [servers, callW, h.onKey, onW]
  cases w.keys.getD i none with
  | none => exact h.nokey
  | some k =>
    simp only [Option.elim, eval_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨h.same rfl rfl rfl rfl, .inr rfl⟩

include hL in
theorem ok_value (i t x) : CallOk (L := L) H P s w (.value i t x) := by
  unfold CallOk
  rw [servers, callW, h.onKey, onW]
  cases hk : w.keys.getD i none with
  | none => exact h.nokey
  | some k =>
    obtain ⟨o, h1, -, l, l', ok, h2, h3, h4, h5, -⟩ := hL.point k.1 t x
    simp only [Option.elim, eval_map, eval_bind, show eval H _ = _ from h2,
      show eval H _ = _ from h3, PMF.pure_map, PMF.pure_bind]
    cases ok with
    | false =>
      obtain rfl : o = none := by cases o <;> simp_all
      exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr (by rw [h5 rfl]; rfl)⟩
    | true =>
      have hr : ∀ f, Rel (L := L) H P (s.1, [(i, t, x)] ++ s.2)
          { w with fn := f, claims := (i, t, x) :: w.claims } := fun f =>
        h.more (new := [(i, t, x)]) rfl rfl rfl rfl fun _ p hp => ⟨hp, by
          obtain rfl : p = _ := by simpa using hp
          exact ⟨k, hk, l', h3⟩⟩
      simp only [Bool.not_true, Bool.false_eq_true, if_false, eval_map]
      cases o with
      | none => exact Lift.map_right (Lift.of_forall fun a ha b _ => by
          obtain rfl : a = _ := by simpa using ha
          exact ⟨hr _, .inl ⟨_, List.mem_cons_self, k, hk, h1⟩⟩)
      | some q =>
        rw [show eval H (S.valW L _ ((S.late L .real).search w.keys) _ _) = _ from
          valW_real (c := S.late L .real) (p := (i, t, x)) rfl hk h1, PMF.pure_map]
        exact Lift.pure ⟨hr _, .inr (by rw [h5 rfl]; rfl)⟩

include hL in
theorem ok_check (i t x y) : CallOk (L := L) H P s w (.check i t x y) := by
  unfold CallOk
  rw [servers, callW, h.onKey, eval_bind]
  refine Lift.bind_right fun ⟨y', f⟩ hy => ?_
  dsimp only
  rw [onW]
  cases hk : w.keys.getD i none with
  | none => exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr rfl⟩
  | some k =>
    obtain ⟨o, h1, -, l, l', ok, h2, h3, h4, -, h5⟩ := hL.point k.1 t x
    obtain ⟨l'', h5, h6⟩ := h5 y
    simp only [Option.elim, eval_map, eval_bind, show eval H _ = _ from h5,
      show eval H _ = _ from h3, PMF.pure_map, PMF.pure_bind]
    have hr : Rel (L := L) H P (s.1, [(i, t, x)] ++ s.2)
        { w with fn := f, claims := (if ok then [(i, t, x)] else []) ++ w.claims } :=
      h.more rfl rfl rfl rfl fun _ p hp => by
        cases ok
        · cases hp
        · obtain rfl : p = _ := by simpa using hp
          exact ⟨by simp, k, hk, l', h3⟩
    by_cases e : ok = o.isSome
    · have : (ok && decide (y' = y)) = decide (o.map (fun q => L.out q (H q)) = some y) := by
        cases o with
        | none => simp [e]
        | some q =>
          have := gives_inj (valW_real (c := S.late L .real) (p := (i, t, x)) rfl hk h1) hy
          cases this; simp [e]
      rw [this, show eval H _ = _ from h6 e, PMF.pure_map]
      exact Lift.pure ⟨hr, .inr rfl⟩
    · obtain ⟨rfl, rfl⟩ : ok = true ∧ o = none := by cases ok <;> cases o <;> simp_all
      exact Lift.map_right (Lift.of_forall fun a ha b _ => by
        obtain rfl : a = _ := by simpa using ha
        exact ⟨hr, .inl ⟨(i, t, x), by simp, k, hk, h1⟩⟩)

include hL hS hP hn in
theorem ok_session (i t xs shown) : CallOk (L := L) H P s w (.session i t xs shown) := by
  unfold CallOk
  rw [servers, callW, h.onKey, onW]
  cases hk : w.keys.getD i none with
  | none => exact h.nokey
  | some k =>
    have hh := h.honest k (mem_of_getD hk)
    simp only [Option.elim, eval_map, session, eval_bind, PMF.map_bind]
    refine lift_bind0 (request_lift (exact := exact) (n := n) k t xs) ?_
    rintro ⟨l, o⟩ - ⟨_, _⟩ - ⟨rfl, rfl, ho⟩
    rcases o with _ | ⟨req, ⟨ck, _⟩, st⟩
    · simp only [Option.map, pure_def, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr (by simp)⟩
    obtain ⟨rfl, ⟨l₀, hv⟩, l₁, hst⟩ := ho _ rfl
    simp only [Option.map, eval_bind, PMF.map_bind]
    refine Lift.bind_same _ fun ⟨l₂, resp⟩ hr => ?_
    rcases resp with _ | resp
    · simp only [pure_def, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr (by simp)⟩
    simp only [eval_bind, PMF.map_bind]
    refine lift_bind0 (finalize_always (exact := exact) (n := n) (ck, t, xs) st resp) ?_
    rintro ⟨⟨l₃, y⟩, _, _⟩ - ⟨⟨_, d⟩, st'⟩ - ⟨rfl, e, -, hf, hy⟩
    dsimp only at e hf hy hv hst
    simp only [pure_def, eval_pure, PMF.pure_map]
    cases shown
    · simp only [Bool.and_false, Bool.not_false, if_true]
      exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr rfl⟩
    rcases y with _ | y
    · obtain rfl : d = none := by simpa using e.symm
      exact Lift.pure ⟨h.same rfl rfl rfl rfl, .inr rfl⟩
    obtain ⟨d, rfl, hz⟩ := hy y rfl
    simp only [Option.isSome_some, Bool.and_true, Bool.not_true, Bool.false_eq_true, if_false,
      if_true, eval_map]
    obtain ⟨hd, hfn⟩ := hS _ _ hh _ _ hv _ _ _ _ _ hst _ _ hr _ _ _ hf
    rw [List.length_map] at hd
    have hlen : P → xs.length = S.nOut := fun p => by
      simpa using ((hP p).1 _ _ _ _ _ hst).1
    have hy' : List.Forall₂ (Val (L := L) H k.1 t) xs y := by
      refine outs_val hL (g := fun x a => X.fn ck (if exact then X.one else a) t x) xs d hd hfn y ?_
      rcases hn with rfl | ⟨rfl, p⟩
      · exact hz
      · rwa [Option.elim, List.take_of_length_le (by simp [hd, hlen p])] at hz
    refine Lift.map_right (Lift.of_forall fun a ha b hb => ?_)
    obtain rfl : a = _ := by simpa using ha
    refine ⟨h.more (new := xs.map (i, t, ·)) rfl rfl rfl rfl fun p a ha => ⟨?_, ?_⟩, ?_⟩
    · rwa [marks, List.take_of_length_le (hlen p).le]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨l', ck', g, e'⟩ := (hP p).2 _ _ hh
      cases gives_inj g hv
      have := ((hP p).1 _ _ _ _ _ hst).2 _ (List.mem_map_of_mem hx)
      rw [e'] at this
      exact ⟨k, hk, this⟩
    · rcases valsW_real hL (c := S.late L .real) rfl hk xs w.fn b hb with ⟨x, hx, g⟩ | g
      · exact .inl ⟨(i, t, x), List.mem_append_left _ (List.mem_map_of_mem hx), k, hk, g⟩
      · exact .inr (by rw [val_unique hy' g])

theorem ok_start (i t xs) : CallOk (L := L) H P s w (.start i t xs) := by
  unfold CallOk
  have hr : ∀ (o : Option (Bytes × (S.capped X exact n).St)), Rel (L := L) H P
      ({ s.1 with sessions := s.1.sessions ++ [o.map Prod.snd] }, [] ++ s.2)
      { w with sessions := w.sessions ++ [(o.map fun o => (o.1, o.2.2)).map Prod.snd] } :=
    fun o => ⟨h.keys, h.labels, by cases o <;> simp [h.sessions], h.honest, h.claims⟩
  rw [servers, callW, h.onKey, onW]
  cases hk : w.keys.getD i none with
  | none =>
    simp only [Option.elim, pure_bind', pure_def, eval_map, eval_pure, PMF.pure_map]
    exact Lift.pure ⟨hr none, .inr rfl⟩
  | some k =>
    simp only [Option.elim, eval_map, eval_bind, PMF.bind_map, PMF.map_comp]
    refine Lift.map_right ?_
    rw [← PMF.bind_pure (eval H (S.requestW X k t _))]
    refine lift_bind0 (request_lift (exact := exact) (n := n) k t xs) ?_
    rintro ⟨l, o⟩ - ⟨_, _⟩ - ⟨rfl, rfl, -⟩
    exact Lift.pure ⟨hr o, .inr (by cases o <;> rfl)⟩

theorem ok_finish (j r) : CallOk (L := L) H P s w (.finish j r) := by
  unfold CallOk
  rw [servers, callW, ← h.sessions, List.getElem?_map]
  rcases e : s.1.sessions[j]? with _ | _ | ⟨a, st⟩
  · exact h.nokey
  · exact h.nokey
  simp only [Option.map_some, eval_map]
  refine Lift.map_iff ((finalize_always (exact := exact) (n := n) a st r).mono ?_ le_rfl)
  rintro o o' ⟨e1, e2, e3, -⟩
  exact ⟨⟨h.keys, h.labels, by simp [List.map_set, e3], h.honest, h.claims⟩, .inr (by rw [e1, e2])⟩

include hL hS hP hn in
theorem call_step (q : Srv) : Lift (Step (L := L) H P) 0
    ((S.marking X exact n q s).eval H) ((S.callW L X (S.late L .real) q w).eval H) := by
  rw [marking, eval_map]
  refine Lift.map_left ?_
  cases q with
  | key src => exact ok_key h src
  | corrupt i => exact ok_corrupt h i
  | upkeep i => exact ok_upkeep h i
  | eval i t r => exact ok_eval h i t r
  | value i t x => exact ok_value hL h i t x
  | check i t x y => exact ok_check hL h i t x y
  | session i t xs shown => exact ok_session hL hS hP hn h i t xs shown
  | start i t xs => exact ok_start h i t xs
  | finish j r => exact ok_finish h j r

end steps

theorem step_lift (hL : S.LastLaws L H) (hS : S.SessionLaw X exact H)
    (hP : P → S.StartLaw L X H ∧ S.Loads H) (hn : n = none ∨ n = some S.nOut ∧ P)
    (q : Q ⊕ Srv) (h : Rel (L := L) H P s w) : Lift (Step (L := L) H P) 0
      ((passing (S.marking X exact n) q s).eval H) ((S.stepW L X (S.late L .real) q w).eval H) := by
  rcases q with q | q
  · refine Lift.of_forall fun a ha b hb => ?_
    obtain rfl : a = (H q, s) := by simpa [passing] using ha
    obtain ⟨e1, e2, e3, e4, e5⟩ := hashW_keeps _ q w b hb
    exact ⟨h.same (tr := []) e1 e3 e4 e2, .inr (e5 rfl).symm⟩
  · rw [stepW, eval_map]
    refine Lift.map_right ?_
    exact (call_step hL hS hP hn h q).mono
      (fun _ _ x => ⟨⟨x.1.1, x.1.2, x.1.3, x.1.4, x.1.5⟩, x.2⟩) le_rfl

theorem Rel.init : Rel (L := L) (exact := exact) (n := n) H P ({}, []) ({} : S.World X) :=
  ⟨rfl, rfl, rfl, by simp, by simp⟩

theorem Rel.zero (h : Rel (L := L) H P s w) (p : P) (z : Zero (L := L) H w) :
    ZeroL (L := L) H s.1.keys s.2 := by
  obtain ⟨a, ha, k, hk, z⟩ := z
  obtain ⟨h1, k', hk', h2⟩ := h.claims p a ha
  cases hk.symm.trans hk'
  refine ⟨a, h1, (k.1, k.2.1), ?_, h.honest k (mem_of_getD hk), h2, z⟩
  rw [h.keys]
  exact (List.getD_map _ none _).trans (by rw [hk]; rfl)

open Classical in
theorem defined_gives (hL : S.LastLaws L H) (w : S.World X) :
    Gives H (S.defined L X w) (decide (¬ Zero (L := L) H w)) := by
  have := eval_every (H := H) (l := w.claims)
    (c := fun p => (w.keys.getD p.1 none).elim (pure true) fun k =>
      Option.isSome <$> L.point k.1 p.2.1 p.2.2)
    (v := fun p => decide (¬ ∃ k, w.keys.getD p.1 none = some k ∧
      Gives H (L.point k.1 p.2.1 p.2.2) none)) fun p _ => by
      cases w.keys.getD p.1 none with
      | none => simp [Gives]
      | some k =>
        obtain ⟨o, h, -⟩ := hL.point k.1 p.2.1 p.2.2
        have : Gives H (L.point k.1 p.2.1 p.2.2) none ↔ o = none :=
          ⟨fun e => gives_inj e (Gives.may h), fun e => e ▸ h⟩
        simp only [Gives, Option.elim, eval_map, show eval H _ = _ from h, PMF.pure_map]
        congr 1
        cases o <;> (simp [show eval H _ = _ from h] at this ⊢; try exact this)
  refine Eq.trans this (congrArg _ ?_)
  rw [Bool.eq_iff_iff]; simp [Zero]

variable {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) (A : M.Adv Srv (Srv.Ans Leak) α)

theorem at_zero (hL : S.LastLaws L H) (c : S.Cfg) :
    Pr ((M.at H e t).run (S.world (M := M) L X c A >>= fun o => (hon (S.defined L X o.2) : M.Prog Bool)))
      (· = false) = Pr ((M.at H e t).run (S.world (M := M) L X c A)) fun o => Zero (L := L) H o.2 := by
  classical
  rw [at_run_bind_hon]
  simp only [show ∀ w, eval H _ = _ from defined_gives hL]
  exact (Pr_map _ _ _).trans (by simp)

theorem at_real (hL : S.LastLaws L H) (hS : S.SessionLaw X exact H) :
    Lift (fun a o => Zero (L := L) H o.2 ∨ a = o.1) 0
      ((M.at H e t).run (Prod.fst <$> serve (M := M) (S.capped X exact none).servers A {}))
      ((M.at H e t).run (S.world (M := M) L X (S.late L .real) A)) := by
  have k : (M.at H e t).run (Prod.fst <$> serve (M := M) (S.capped X exact none).servers A {}) =
      (M.at H e t).run (Prod.fst <$> serve (M := M) (S.marking X exact none) A ({}, [])) := by
    rw [← at_serve H e t, ← at_serve H e t]
    exact serve_fst_eq e t (fun a b => a = b.1) (fun q _ s' e => by
      subst e; rw [marking, eval_map]
      exact Lift.map_right (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)) A rfl
  rw [k, ← serve_expose, world, ← at_serve H e t, ← at_serve H e t]
  refine (run_map' (M := M.at H e t) ..).symm ▸ Lift.map_left ?_
  exact (serve_until_bad e t (Rel (L := L) H False) (fun _ => False) (Zero (L := L) H) (by simp)
    (fun q w z o ho => z.mono (stepW_grows _ q w o ho).1 (stepW_grows _ q w o ho).2)
    (fun q _ _ h _ _ => (step_lift hL hS (by simp) (.inl rfl) q h).mono
      (fun _ _ x => .inr (x.2.imp_right (⟨·, x.1⟩))) le_rfl) (expose (M := M) A) Rel.init).mono
    (fun _ _ x => (x.resolve_left id).imp_right And.left) le_rfl

variable {A} {ok : (∀ q, R q) → Prop}

theorem zeroAdv_eq : S.zeroAdv L X A = Pr (M.run (S.world (M := M) L X (S.late L .real) A >>= fun o =>
    hon (S.defined L X o.2))) (· = false) := by
  simp only [zeroAdv, Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]

/-- The servers with simulated clients are the first hybrid world, until an evaluation fails at a
permitted point. -/
theorem real_world (hM : M.Pointwise ok) (hL : ∀ H, ok H → S.LastLaws L H)
    (hS : ∀ H, ok H → S.SessionLaw X exact H) :
    Close (S.zeroAdv L X A) ((S.fresh.simulated { X with } exact).real A)
      (M.run (Prod.fst <$> S.world (M := M) L X (S.late L .real) A)) := by
  rw [← capped_none, zeroAdv_eq]
  refine hM.close_bad fun H hH τ e t => ?_
  have := (at_real e t A (hL H hH) (hS H hH)).close_bad_right (u := id) (v := Prod.fst) fun _ _ => id
  rw [zero_add, PMF.map_id, ← at_zero e t A (hL H hH), ← run_map' (M := M.at H e t)] at this
  exact this

/-! ### The zero event -/

theorem ZeroL.mono {k k' : List (Option (S.SK × Bytes))} {tr tr'} (h : ZeroL (L := L) H k tr)
    (hk : k <+: k') (ht : tr ⊆ tr') : ZeroL (L := L) H k' tr' := by
  obtain ⟨p, hp, a, h1, h2⟩ := h
  obtain ⟨l, rfl⟩ := hk
  exact ⟨p, ht hp, a, getD_append h1, h2⟩

theorem marking_grows (q) (s : (S.capped X exact n).Servers × List Triple) :
    Always H (S.marking X exact n q s) fun o =>
      (∃ l, o.2.1.keys = s.1.keys ++ l ∧ l.length ≤ q.wKey) ∧ o.2.2 = S.marks q ++ s.2 := by
  intro o ho
  simp only [marking, May, eval_map, PMF.mem_support_map_iff] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  exact ⟨servers_keys _ q s.1 a ha, rfl⟩

theorem at_zero_le (hL : S.LastLaws L H) (hS : S.SessionLaw X exact H) (h1 : S.StartLaw L X H)
    (h2 : S.Loads H) :
    Pr ((M.at H e t).run (S.world (M := M) L X (S.late L .real) A)) (fun o => Zero (L := L) H o.2) ≤
      Pr ((M.at H e t).run (serve (M := M) (S.marking X exact (some S.nOut)) A ({}, [])))
        fun o => ZeroL (L := L) H o.2.1.keys o.2.2 := by
  rw [← serve_expose, world, ← at_serve H e t, ← at_serve H e t]
  have := (serve_until_bad e t (h := passing (S.marking X exact (some S.nOut)))
    (h' := S.stepW L X (S.late L .real))
    (fun s w => Rel (L := L) H True s w ∧ ¬ Zero (L := L) H w)
    (fun s => ZeroL (L := L) H s.1.keys s.2) (fun _ => False) (fun q s z o ho => by
      rcases q with q | q
      · obtain rfl : o = (H q, s) := by simpa [passing] using ho
        exact z
      · obtain ⟨⟨l, a, -⟩, b⟩ := marking_grows q s o ho
        exact z.mono ⟨l, a.symm⟩ (b ▸ List.subset_append_right _ _)) (by simp)
    (fun q _ _ h _ _ => (step_lift hL hS (fun _ => ⟨h1, h2⟩) (.inr ⟨rfl, trivial⟩) q h.1).mono
      (fun a b x => by
        by_cases z : Zero (L := L) H b.2
        exacts [.inl (x.1.zero trivial z), .inr (.inr ⟨x.2.resolve_left z, x.1, z⟩)]) le_rfl)
    (expose (M := M) A) ⟨Rel.init, by simp [Zero]⟩).close_bad_left (u := fun _ => False)
    (v := fun o => Zero (L := L) H o.2) (bad := fun o => ZeroL (L := L) H o.2.1.keys o.2.2)
    fun a b x => x.imp_right fun y => (eq_false (y.resolve_left id).2.2).symm
  have := (this id).2
  rw [Pr_map, Pr_map, pr_eq_zero (E := fun _ => id False) (by simp), zero_add, zero_add] at this
  exact this

variable (S) in
/-- The points grouped by key. -/
def group (keys : List (Option (S.SK × Bytes))) (tr : List Triple) :
    List ((Bytes × Bytes) × List (Bytes × Bytes)) :=
  (List.range keys.length).filterMap fun i => (keys.getD i none).map fun k =>
    ((k.2, S.ref k.1), (tr.filter (·.1 = i)).map Prod.snd)

theorem group_length (keys tr) : (S.group keys tr).length ≤ keys.length :=
  (List.length_filterMap_le ..).trans (by simp)

theorem group_sum (keys tr) : ((S.group keys tr).map (·.2.length)).sum ≤ tr.length := by
  have a : ∀ m, ((List.range m).map fun i => tr.countP (·.1 = i)).sum = tr.countP (·.1 < m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      clear ih
      induction tr with
      | nil => rfl
      | cons p tr ih =>
        simp only [List.countP_cons, decide_eq_true_eq] at ih ⊢
        split_ifs <;> omega
  refine le_trans ?_ ((a keys.length).le.trans List.countP_le_length)
  unfold group
  induction List.range keys.length with
  | nil => simp
  | cons i l ih =>
    rw [List.filterMap_cons]
    cases keys.getD i none with
    | none => simpa using ih.trans (Nat.le_add_left _ _)
    | some k => simpa [List.countP_eq_length_filter] using ih

theorem always_every_false {l : List (Comp Q R Bool)} {c} (hc : c ∈ l) (h : Gives H c false) :
    Always H (every l) (· = false) := by
  induction l with
  | nil => cases hc
  | cons a l ih =>
    intro b hb
    simp only [every_cons, May, eval_bind, PMF.mem_support_bind_iff, eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hb
    obtain ⟨x, hx, y, hy, rfl⟩ := hb
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [gives_inj h hx]
    · simp [ih hc y hy]

theorem gives_of_always {γ} {c : Comp Q R γ} {a} (h : Always H c (· = a)) : Gives H c a := by
  rw [Gives, ← PMF.bind_pure (c.eval H), bind_congr_support _ (g := fun _ => PMF.pure a)
    fun b hb => by rw [h b hb], PMF.bind_const]

theorem ZeroL.undefined (hL : S.LastLaws L H) (h2 : S.Loads H) (h3 : S.Consistent H) {keys tr}
    (z : ZeroL (L := L) H keys tr) :
    Always H (every ((S.group keys tr).map fun c => (!·) <$> S.undefined L c)) (· = false) := by
  obtain ⟨⟨i, t, x⟩, hp, k, hk, hh, ⟨l, ha⟩, hz⟩ := z
  have hi : i < keys.length := by
    by_contra hi; rw [List.getD_eq_default _ _ (by omega)] at hk; cases hk
  refine always_every_false (List.mem_map_of_mem (a := ((k.2, S.ref k.1), (tr.filter (·.1 = i)).map Prod.snd))
    (List.mem_filterMap.2 ⟨i, by simpa using hi, by rw [show keys.getD i none = _ from hk]; rfl⟩)) ?_
  obtain ⟨l', ck, hv, e⟩ := h2 _ _ hh
  obtain ⟨s, hs, l₀, hg⟩ := hh
  obtain ⟨o, g1, -, l₁, -, -, g2, -⟩ := hL.point k.1 t x
  obtain rfl : o = none := gives_inj hz (Gives.may g1)
  have hf := h3 s hs l₀ _ _ hg t x
  rw [show eval H _ = _ from g2, PMF.pure_map] at hf
  have := gives_of_always (always_every_false (H := H) (List.mem_map_of_mem (f := fun tx : Bytes × Bytes => do
      let (_, ok) ← L.permit (S.ref k.1) tx.1 tx.2.length
      (fun y => !ok || y.isSome) <$> S.fn k.2 (S.ref k.1) tx.1 tx.2) (a := (t, x))
      (l := (tr.filter (·.1 = i)).map Prod.snd)
      (List.mem_map.2 ⟨(i, t, x), by simpa using hp, rfl⟩)) (by
    simp [Gives, show eval H _ = _ from ha, hf, PMF.pure_map]))
  simp only [Gives, Scheme.undefined, eval_map, eval_bind, show eval H _ = _ from hv, PMF.pure_bind, e]
  rw [show eval H _ = _ from this]; simp [PMF.pure_map]

theorem serve_measure {h : ∀ q, σ → Comp Q R (RG q × σ)} (μ : σ → ℕ) {v : G → ℕ}
    (hμ : ∀ q s, Always H (h q s) fun o => μ o.2 ≤ μ s + v q) {B : M.Adv G RG α} {m}
    (hB : Calls B v m) (s : σ) :
    ∀ o ∈ ((M.at H e t).run (serve (M := M) h B s)).support, μ o.2 ≤ μ s + m := by
  intro o ho
  rw [← at_serve H e t, serve_eq_drive, at_run] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  rw [run_drive (M := M.at H e t)] at ho'
  obtain ⟨o, h1, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
  refine Cost.run_measure (fun x : σ × τ => μ x.1) ?_ hB (s, t) o h1
  clear ho ho' h1
  rintro (q | q) s o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · exact le_rfl
  · rw [at_hon'] at ho'
    obtain ⟨o, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
    exact hμ q _ o h2

variable {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ}

theorem cost_mapM {γ δ} {f : γ → Comp Q R δ} {c} (hf : ∀ a, (f a).QBound c) (l : List γ) :
    (l.mapM f).QBound (l.length * c) := by
  induction l with
  | nil => exact .pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (hf a).bind' (fun _ => ih.bind (m := 0) fun _ => .pure ..)
      (by rw [List.length_cons, Nat.succ_mul]; omega)

theorem cost_marking (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (q s) :
    (S.marking X exact (some S.nOut) q s).QBound
      (cKey * (q.wKey + q.wUpkeep) + cEval * q.wEval + cVal * (q.wValue + q.wCheck) +
        (cLoad + cBlind + cEval + cFin + S.nOut * cVal) * q.wSession +
        (cFin + S.nOut * cVal) * q.wFinish) := by
  have ok : ∀ {γ i} {d : γ} {c m}, (∀ a b, (c a b).QBound m) →
      ((S.capped X exact (some S.nOut)).onKey s.1 i d c).QBound m := fun h => by
    unfold onKey; split
    exacts [(h _ _).map _, .pure ..]
  have fin : ∀ st r, (S.capFin X exact (some S.nOut) st r).QBound (cFin + S.nOut * cVal) :=
    fun st r => (hC.finish _ _).bind fun ⟨⟨l, d⟩, st'⟩ => by
      cases d with
      | none => exact .pure ..
      | some d =>
        exact ((cost_mapM (fun _ => (hC.xfn ..).map _) _).mono
          (Nat.mul_le_mul_right _ (List.length_take_le ..))).bind (m := 0) fun _ => .pure ..
  have req : ∀ a b t xs, ((S.capped X exact (some S.nOut)).request a b t xs).QBound
      (cLoad + cBlind) := fun a b t xs => (hC.validate _ _).bind fun ⟨l, o⟩ => by
    cases o with
    | none => exact .pure ..
    | some ck => exact ((hC.start ..).map _).map _
  refine Cost.map ?_ _
  cases q <;> rw [servers] <;>
    simp only [Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish,
      mul_zero, mul_one, add_zero, zero_add]
  · rename_i src
    have : ((S.capped X exact (some S.nOut)).newSeed src s.1).QBound 0 := by
      rcases src with _ | ⟨j, l⟩ <;> rw [newSeed]
      · exact (Cost.coin _ 0).map _
      · split
        · exact .pure ..
        · exact (Cost.coin _ 0).bind (m := 0) fun _ => (Cost.coin _ 0).bind (m := 0) fun _ => .pure ..
    refine this.bind' (m := cKey) (fun ⟨o, _⟩ => ?_) (by omega)
    cases o with
    | none => exact .pure ..
    | some seed => exact (hC.keyGen _).bind (m := 0) fun _ => .pure ..
  · exact ok fun _ _ => .pure ..
  · exact ok fun _ _ => (hC.upkeep _).map _
  · exact ok fun _ _ => (hC.blindEval ..).map _
  · exact ok fun _ _ => (hC.evaluate ..).map _
  · exact ok fun _ _ => (hC.verify ..).map _
  · refine ok fun a b => Cost.map ?_ _
    refine (req a b _ _).bind' (m := cEval + (cFin + S.nOut * cVal)) (fun ⟨l, o⟩ => ?_) (by omega)
    rcases o with _ | ⟨r, st⟩
    · exact .pure ..
    refine (hC.blindEval ..).bind fun ⟨l, o⟩ => ?_
    cases o with
    | none => exact .pure ..
    | some resp => exact (fin _ _).bind (m := 0) fun _ => .pure ..
  · exact (ok fun a b => req a b _ _).bind' (m := 0) (fun _ => .pure ..) (by omega)
  · split
    exacts [(fin _ _).map _, .pure ..]

theorem marks_length (q : Srv) :
    (S.marks q).length ≤ q.wValue + q.wCheck + S.nOut * q.wSession := by
  cases q with
  | session i t xs b => cases b <;> simp [marks, Srv.wSession]
  | _ => simp [marks, Srv.wValue, Srv.wCheck]

/-- **The zero event**, from `ZeroCore`. -/
theorem zeroAdv_le {ε} (hM : M.Pointwise ok) (hL : ∀ H, ok H → S.LastLaws L H)
    (hS : ∀ H, ok H → S.SessionLaw X exact H) (h1 : ∀ H, ok H → S.StartLaw L X H)
    (h2 : ∀ H, ok H → S.Loads H) (h3 : ∀ H, ok H → S.Consistent H)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (hZ : S.ZeroCore M L ε)
    (h : SrvBound A qH qK qU qE qF qV qS qN) :
    S.zeroAdv L X A ≤ ε (qH + (cKey * (qK + qU) + cEval * qE + cVal * (qF + qV) +
      (cLoad + cBlind + cEval + cFin + S.nOut * cVal) * qS + (cFin + S.nOut * cVal) * qN))
      qK (qF + qV + S.nOut * qS) := by
  refine le_trans ?_ (hZ (alone ((fun o => S.group o.2.1.keys o.2.2) <$>
    serve (S.marking X exact (some S.nOut)) A ({}, []))) _ qK (qF + qV + S.nOut * qS)
    (.alone ((cost_serve (cost_marking hC) h.hash (((((h.key.add h.upkeep).smul _).add
      (h.eval.smul _)).add ((h.value.add h.check).smul _)).add (h.session.smul _) |>.add
      (h.finish.smul _)) _).map _)))
  rw [zeroAdv_eq, ← add_zero (Pr (M.run (serve _ _ _ >>= _)) _)]
  refine hM.pr_le fun H hH τ e t => ?_
  refine (at_zero e t A (hL H hH) _).trans_le ((at_zero_le e t (hL H hH) (hS H hH) (h1 H hH)
    (h2 H hH)).trans ?_)
  have k : (serve (σ := Unit) (fun q => q.elim) (alone ((fun o => S.group o.2.1.keys o.2.2) <$>
      serve (S.marking X exact (some S.nOut)) A ({}, [])) : M.Adv Empty Empty.elim _) () >>=
      fun x => match x with
        | (cs, _) => if cs.length ≤ qK ∧ (cs.map (·.2.length)).sum ≤ qF + qV + S.nOut * qS then
          hon (every (cs.map fun c => (!·) <$> S.undefined L c)) else pure true) =
      serve (S.marking X exact (some S.nOut)) A ({}, []) >>= fun o => hon
        (if (S.group o.2.1.keys o.2.2).length ≤ qK ∧
          ((S.group o.2.1.keys o.2.2).map (·.2.length)).sum ≤ qF + qV + S.nOut * qS then
          every ((S.group o.2.1.keys o.2.2).map fun c => (!·) <$> S.undefined L c) else pure true) := by
    simp only [serve_alone, Functor.map_map, bind_map_left]
    congr 1; funext o; split <;> rfl
  rw [add_zero]
  refine le_trans ?_ (congrArg (fun c => Pr ((M.at H e t).run c) (· = false)) k).ge
  refine le_trans ?_ (congrArg (Pr · (· = false)) (at_run_bind_hon H e t _ _)).ge
  rw [pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with z c
  · rw [gives_of_always (z.undefined (hL H hH) (h2 H hH) (h3 H hH))]
    simp
  · refine absurd ⟨(group_length ..).trans ?_, (group_sum ..).trans ?_⟩ c
    · simpa using serve_measure e t (fun s => s.1.keys.length) (fun q s o ho => by
        obtain ⟨⟨l, a, b⟩, -⟩ := marking_grows q s o ho
        simp only [a, List.length_append]; omega) h.key _ o ho
    · simpa using serve_measure e t (fun s => s.2.length) (fun q s o ho => by
        have := marks_length (S := S) q
        simp only [(marking_grows q s o ho).2, List.length_append]; omega)
        ((h.value.add h.check).add (h.session.smul S.nOut)) _ o ho
  all_goals exact zero_le

theorem HonestLaws.toLoads {reply again} (h : S.HonestLaws X reply again H) : S.Loads H :=
  fun _ _ ⟨s, hs, l, hk⟩ => h.loads s hs l _ _ hk

end Scheme
end Sylvanite.Final
