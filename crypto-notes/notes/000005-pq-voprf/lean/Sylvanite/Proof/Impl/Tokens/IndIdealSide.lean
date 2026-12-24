import Sylvanite.Proof.Impl.Tokens.IndIdealRel
import Sylvanite.Proof.Impl.Tokens.HostedHide
import Sylvanite.Proof.Math.Tokens.IdealHop
/-! The relation for a client: `Glob`, `Store`, `Has` and `SideOk`, with `Frame` for what a step may change. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind
open Client (Keys)
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {X : S.ClientSim} (H : ∀ q, R q) (k : Kind) (l : Limits) (slack : ℕ) (code : U8)
  [Secrets]

namespace Lo
variable (x : Lo X)
abbrev host := x.1
abbrev notes := x.2.1
abbrev w := x.2.2.1.1
abbrev N := x.2.2.1.2
abbrev bk := x.2.2.2
end Lo

structure Glob (h : Tally) (x : Lo X) (σ : Notes) (c : Blinded S.CK X.St) : Prop where
  core' : x.bk.2 = c
  base : Base X H x.w x.N x.bk σ
  shared : h.toShared = σ.toShared
  len : x.host.objs.length = h.objs ∧ x.notes.length = h.objs ∧ x.w.objs.length = h.objs
  headers : x.w.headers.length = h.headers
  unused : ∀ j, σ.users ≤ j → (∀ y, y / 3 = j → x.w.wallets y = []) ∧ x.host.count j = [] ∧ x.host.latest j = 0

structure Store (c : accept.Config) (ahead no : ℕ) (a : Whole) (x : Lo X) (σ : Notes) : Prop where
  num : no < σ.users ∧ no < l.stores
  cfg : c.failures.val ≤ l.failures ∧ a.no = no ∧ (admitted code k c).isSome
  count : a.count = x.host.count no
  latest : x.host.latest no ≤ σ.time + ahead + slack
  wallet : ∀ y < 3, Wallet k x.N σ (x.w.wallets (3 * no + y)) ∧ a.stock y = blanks (x.w.wallets (3 * no + y))

def Has (c : accept.Config) (no n : ℕ) (s : Seat) (x : Lo X) (σ : Notes) : Prop :=
  ∃ o g z, x.w.objs[n]? = some o ∧ x.host.objs[n]? = some g ∧ x.notes[n]? = some z ∧
    Seated k c no (x.w.wallets no) x.N σ o g z s

structure SideOk (s : Side) (x : Lo X) (σ : Notes) : Prop where
  blank : s.whole.cfg = none → s.whole.stock = (fun _ => ⟨0, []⟩) ∧ s.whole.count = []
  store : ∀ c ahead, s.whole.cfg = some (c, ahead) → Store k l slack code c ahead s.no s.whole x σ
  empty : ∀ lane i, s.obj lane i = none → s.whole.seats lane i = {}
  tabs : ∀ lane i n, s.obj lane i = some n → ∃ c ahead, s.whole.cfg = some (c, ahead) ∧
    Has k (completed c) (3 * s.no + i % 3) n (s.whole.seats lane i) x σ
  inj : ∀ lane i lane' i' n, s.obj lane i = some n → s.obj lane' i' = some n → lane = lane' ∧ i = i'
  held : ∀ lane i n o p e u v, s.obj lane i = some n → x.w.objs[n]? = some o → atV o.pos = .keySeal p e u v →
    σ.shorts (s.no, lane, i) = v

/-- Only store `no` and the objects in `T` change. -/
structure Frame (no : ℕ) (T : ℕ → Prop) (x x' : Lo X) (σ σ' : Notes) (n : ℕ) : Prop where
  keys : x.N.keys <+: x'.N.keys
  sess : x.N.sess <+: x'.N.sess
  valid : σ.valid ⊆ σ'.valid ∧ σ.chosen ⊆ σ'.chosen
  reqs : ∀ j < x.N.sess.length, σ'.reqs j = σ.reqs j
  same : σ'.time = σ.time ∧ σ'.users = σ.users ∧ σ'.starts ≤ σ.starts + n
  len : x.w.objs.length ≤ x'.w.objs.length
  objs : ∀ m, ¬ T m → m < x.w.objs.length →
    x'.w.objs[m]? = x.w.objs[m]? ∧ x'.host.objs[m]? = x.host.objs[m]? ∧ x'.notes[m]? = x.notes[m]?
  others : ∀ j ≠ no, (∀ y, y / 3 = j → x'.w.wallets y = x.w.wallets y) ∧ x'.host.count j = x.host.count j ∧ x'.host.latest j = x.host.latest j
  keeps : ∀ j c p a, Sane c (x.w.wallets j) p a → Sane c (x'.w.wallets j) p a
  shorts : ∀ y, y.1 ≠ no → σ'.shorts y = σ.shorts y

variable {H k l slack code} {x x' x'' : Lo X} {σ σ' σ'' : Notes} {s s' : Side} {no n n' : ℕ} {T T' : ℕ → Prop}
omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem Frame.refl : Frame no T x x σ σ n :=
  ⟨List.prefix_rfl, List.prefix_rfl, ⟨.refl _, .refl _⟩, fun _ _ => rfl, ⟨rfl, rfl, by omega⟩, le_rfl,
    fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨fun _ _ => rfl, rfl, rfl⟩, fun _ _ _ _ h => h, fun _ _ => rfl⟩

theorem Frame.trans (f : Frame no T x x' σ σ' n) (g : Frame no T' x' x'' σ' σ'' n')
    (t : ∀ m, T' m → T m ∨ x.w.objs.length ≤ m) : Frame no T x x'' σ σ'' (n + n') where
  keys := f.keys.trans g.keys
  sess := f.sess.trans g.sess
  valid := ⟨List.Subset.trans f.valid.1 g.valid.1, List.Subset.trans f.valid.2 g.valid.2⟩
  reqs j h := (g.reqs j (h.trans_le f.sess.length_le)).trans (f.reqs j h)
  same := by have := f.same; have := g.same; omega
  len := f.len.trans g.len
  objs m a b := by
    have := f.objs m a b
    have := g.objs m (fun c => (t m c).elim a b.not_ge) (b.trans_le f.len)
    grind
  others j h := by have := f.others j h; have := g.others j h; grind
  keeps j c p a h := g.keeps _ _ _ _ (f.keeps _ _ _ _ h)
  shorts y h := (g.shorts y h).trans (f.shorts y h)

theorem Seated.shared {c cur N o g z t} (h : Seated k c no cur N σ o g z t) (y) :
    Seated k c no cur N { σ with toShared := y } o g z t :=
  { h with busy := fun ra e => let ⟨a, go, r⟩ := h.busy ra e; ⟨a, { go with }, r⟩ }

theorem Frame.grows (f : Frame no T x x' σ σ' n) : Grows x.N x'.N σ { σ' with toShared := σ.toShared } :=
  ⟨f.keys, f.sess, f.valid, f.reqs, rfl, rfl, Nat.le_succ _⟩

theorem Has.frame {c j m t} (h : Has k c j m t x σ) (f : Frame no T x x' σ σ' n) (a : ¬ T m) : Has k c j m t x' σ' := by
  obtain ⟨o, g, z, e₁, e₂, e₃, h⟩ := h
  obtain ⟨b₁, b₂, b₃⟩ := f.objs m a (List.getElem?_eq_some_iff.1 e₁).1
  exact ⟨o, g, z, b₁ ▸ e₁, b₂ ▸ e₂, b₃ ▸ e₃, (h.grow f.grows (f.keeps j)).shared σ'.toShared⟩

theorem Has.lt {c j m t} (h : Has k c j m t x σ) : m < x.w.objs.length :=
  let ⟨_, _, _, e, _⟩ := h; (List.getElem?_eq_some_iff.1 e).1

theorem Has.user {c c' j j' m t t'} (h : Has k c j m t x σ) (h' : Has k c' j' m t' x σ) : j = j' := by
  obtain ⟨_, _, _, e, _, _, h⟩ := h
  obtain ⟨_, _, _, e', _, _, h'⟩ := h'
  cases e.symm.trans e'
  exact h.no.1.symm.trans h'.no.1

/-- Another client. -/
theorem SideOk.frame (h : SideOk k l slack code s x σ) (f : Frame no T x x' σ σ' n)
    (ne : s.whole.cfg.isSome → s.no ≠ no) (t : ∀ lane i m, s.obj lane i = some m → ¬ T m) :
    SideOk k l slack code s x' σ' :=
  { h with
    store := fun c ah e => by
      have q := h.store c ah e
      obtain ⟨a, b, d⟩ := f.others _ (ne (by simp [e]))
      exact ⟨f.same.2.1 ▸ q.num, q.cfg, b ▸ q.count, by rw [d, f.same.1]; exact q.latest, fun y hy => by
        rw [a _ (by omega)]; exact ⟨((q.wallet y hy).1.grow f.grows :), (q.wallet y hy).2⟩⟩
    tabs := fun lane i m e => let ⟨c, ah, a, b⟩ := h.tabs lane i m e; ⟨c, ah, a, b.frame f (t _ _ _ e)⟩
    held := fun lane i m o p e u v a b d => by
      obtain ⟨_, _, q, ha⟩ := h.tabs lane i m a
      rw [(f.objs m (t _ _ _ a) ha.lt).1] at b
      rw [f.shorts _ (ne (by simp [q]))]; exact h.held _ _ _ _ _ _ _ _ a b d }

theorem SideOk.later (h : SideOk k l slack code s x σ) {y : Shared} (a : σ.time ≤ y.time) (b : σ.users ≤ y.users) :
    SideOk k l slack code s x { σ with toShared := y } :=
  { h with
    store := fun c ah e => let q := h.store c ah e
      ⟨⟨q.num.1.trans_le b, q.num.2⟩, q.cfg, q.count, q.latest.trans (by dsimp only; omega), q.wallet⟩
    tabs := fun lane i m e => let ⟨c, ah, a, o, g, z, e₁, e₂, e₃, b⟩ := h.tabs lane i m e
      ⟨c, ah, a, o, g, z, e₁, e₂, e₃, b.shared y⟩ }

theorem put_same {α} (f : Bool → ℕ → α) (a i y) : put f a i y a i = y := by simp [put]
theorem put_ne {α} (f : Bool → ℕ → α) {a i b j} (y) (h : ¬ (b = a ∧ j = i)) : put f a i y b j = f b j := by
  by_cases e : b = a
  · subst e; simp [put, Function.update_of_ne (fun q => h ⟨rfl, q⟩)]
  · simp [put, Function.update_of_ne e]

/-- The client whose object `m` has moved. -/
theorem SideOk.put (h : SideOk k l slack code s x σ) {c ah lane i m t} (e : s.whole.cfg = some (c, ah))
    (f : Frame s.no (· = m) x x' σ σ' n) (hm : s.obj lane i = some m ∨ x.w.objs.length ≤ m)
    (e₁ : s'.whole.cfg = some (c, ah)) (e₂ : s'.no = s.no) (e₃ : s'.obj = put s.obj lane i (some m))
    (e₄ : s'.whole.seats = put s.whole.seats lane i t) (st : Store k l slack code c ah s.no s'.whole x' σ')
    (ha : Has k (completed c) (3 * s.no + i % 3) m t x' σ')
    (sh : ∀ y ≠ (s.no, lane, i), σ'.shorts y = σ.shorts y)
    (hh : ∀ o p e u v, x'.w.objs[m]? = some o → atV o.pos = .keySeal p e u v → σ'.shorts (s.no, lane, i) = v) :
    SideOk k l slack code s' x' σ' := by
  have old : ∀ a j, ¬ (a = lane ∧ j = i) → s.obj a j ≠ some m := fun a j q y => hm.elim
    (fun z => q (h.inj _ _ _ _ _ y z)) fun z => by obtain ⟨_, _, _, b⟩ := h.tabs _ _ _ y; exact z.not_gt b.lt
  refine ⟨by simp [e₁], fun _ _ q => by cases e₁.symm.trans q; exact e₂ ▸ st, fun a j => ?_, fun a j m' => ?_, ?_, fun a j m' o p e' u v => ?_⟩
  rotate_right
  · rw [e₃, e₂]
    by_cases q : a = lane ∧ j = i
    · obtain ⟨rfl, rfl⟩ := q
      rw [put_same]; rintro ⟨⟩; exact hh _ _ _ _ _
    · rw [put_ne _ _ q, sh _ (by simpa using q)]
      intro y b
      obtain ⟨_, _, _, ha⟩ := h.tabs _ _ _ y
      rw [(f.objs m' (fun z => old a j q (z ▸ y)) ha.lt).1] at b
      exact h.held _ _ _ _ _ _ _ _ y b
  · rw [e₃, e₄]
    by_cases q : a = lane ∧ j = i
    · obtain ⟨rfl, rfl⟩ := q; simp [put_same]
    · rw [put_ne _ _ q, put_ne _ _ q]; exact h.empty a j
  · rw [e₃, e₄, e₂, e₁]
    by_cases q : a = lane ∧ j = i
    · obtain ⟨rfl, rfl⟩ := q
      rw [put_same, put_same]; rintro ⟨⟩; exact ⟨c, ah, rfl, ha⟩
    · rw [put_ne _ _ q, put_ne _ _ q]
      intro y
      obtain ⟨c', ah', u, b⟩ := h.tabs _ _ _ y
      exact ⟨c', ah', e ▸ u, b.frame f fun z => old a j q (z ▸ y)⟩
  · intro a j a' j' m'
    rw [e₃]
    by_cases q : a = lane ∧ j = i <;> by_cases q' : a' = lane ∧ j' = i
    · exact fun _ _ => ⟨q.1.trans q'.1.symm, q.2.trans q'.2.symm⟩
    · rw [put_ne _ _ q', q.1, q.2, put_same]; rintro ⟨⟩ y; exact (old _ _ q' y).elim
    · rw [put_ne _ _ q, q'.1, q'.2, put_same]; rintro y ⟨⟩; exact (old _ _ q y).elim
    · rw [put_ne _ _ q, put_ne _ _ q']; exact h.inj _ _ _ _ _

theorem SideOk.gone (h : SideOk k l slack code s x σ) (lane i) : SideOk k l slack code (s.gone lane i) x σ := by
  refine ⟨h.blank, fun c ah e => { h.store c ah e with }, fun a j => ?_, fun a j m => ?_, fun a j a' j' m => ?_, fun a j m o p e u v => ?_⟩ <;>
    simp only [Side.gone] <;> by_cases q : a = lane ∧ j = i
  · obtain ⟨rfl, rfl⟩ := q; simp [put_same]
  · rw [put_ne _ _ q, put_ne _ _ q]; exact h.empty a j
  · obtain ⟨rfl, rfl⟩ := q; simp [put_same]
  · rw [put_ne _ _ q, put_ne _ _ q]; exact h.tabs a j m
  · obtain ⟨rfl, rfl⟩ := q; simp [put_same]
  · rw [put_ne _ _ q]
    by_cases q' : a' = lane ∧ j' = i
    · obtain ⟨rfl, rfl⟩ := q'; simp [put_same]
    · rw [put_ne _ _ q']; exact h.inj _ _ _ _ _
  · obtain ⟨rfl, rfl⟩ := q; simp [put_same]
  · rw [put_ne _ _ q]; exact h.held _ _ _ _ _ _ _ _

omit [Secrets] in
theorem setting {c} {P : Prop} (h : P ∧ (admitted code k c).isSome) :
    admitted code k c = some (completed c) ∧ Setting k (completed c) ∧
      val (accept.config_ok (completed c)) = some true := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h.2
  unfold admitted completed at *
  rcases q : (val (kind.kind c.kind.value)).join with _ | y <;> rw [q] at e
  · cases e
  simp only [Option.bind_some, Option.elim] at e ⊢
  split at e
  swap; · cases e
  rename_i g
  have ok : Client.ConfigOk (cfgV { c with kind := y }) := by
    obtain ⟨b, e, g'⟩ := Un.val_of_spec (config_ok_spec { c with kind := y })
    exact g' (Option.some.inj (e.symm.trans g.2.1))
  exact ⟨if_pos g, ⟨ok, g.2.2⟩, g.2.1⟩

theorem lookup_keys {f : Bytes × Bytes → Bytes × S.CK → Prop} (hf : ∀ a b, f a b → a.1 = b.1) {u v}
    (h : List.Forall₂ f u v) {r} (m : r ∈ u.map Prod.fst) :
    ∃ pk ck, u.lookup r = some pk ∧ v.lookup r = some ck ∧ f (r, pk) (r, ck) := by
  induction h with
  | nil => cases m
  | @cons a b _ _ x _ ih =>
    obtain ⟨a, pk⟩ := a; obtain ⟨b, ck⟩ := b
    obtain rfl : a = b := hf _ _ x
    by_cases e : r = a
    · subst e; exact ⟨pk, ck, by simp, by simp, x⟩
    · have : (r == a) = false := by simpa using e
      simpa only [List.lookup, this] using ih ((List.mem_cons.1 m).resolve_left e)

end Sylvanite.Tok.Ind
