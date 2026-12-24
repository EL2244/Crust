import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvAsked
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvLeft
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {S : Kept T} {L : Seen (Below T)}

def Has (g : (z : Ora T ⊕ Cell G) → Below T z) (L : Seen (Below T)) (x : Point G) : Prop := ⟨.inl (.h x), g (.inl (.h x))⟩ ∈ L
theorem Has.mono {x : Point G} {L'} (h : Has g L x) (s : L ⊆ L') : Has g L' x := s h
theorem Has.same {x y : Point G} (a : Apart mark L) (hx : Has g L x) (hy : Has g L y)
    (e : mark (.inl (.h x)) (g (.inl (.h x))) = mark (.inl (.h y)) (g (.inl (.h y)))) : x = y := by
  have := a _ hx _ hy e; simpa using this
theorem Has.seed {s s' : Key} {sid sid' : Dig} {C C' : PieceSet G} (a : Apart mark L) (h : Has g L (.pieceKey s sid C))
    (h' : Has g L (.pieceKey s' sid' C')) (e : (at' g (.pieceKey s sid C)).2 = (at' g (.pieceKey s' sid' C')).2) :
    s = s' ∧ sid = sid' ∧ C = C' := by
  have := Has.same a h h' (by simp only [mark]; exact congrArg some e)
  injection this with h1 h2 h3; exact ⟨h1, h2, h3⟩
theorem has_of {i : Party G} {p : Y T α} {x : Point G} (s : logOf g (asked g (p.run.via (priv i))) ⊆ L)
    (m : .h x ∈ asked (reads g i) p.run) (w : watch (T := T) (.inl (.h x))) : Has g L x := by
  refine s (mem_logOf g (asked_via g (priv i) p.run m ?_) w)
  cases x <;> first | exact List.mem_singleton.2 rfl | cases w
theorem has_base {p : Y T α} {x : Point G} (s : logOf g (asked g (p.run.via base)) ⊆ L)
    (m : .h x ∈ asked (plainly g) p.run) (w : watch (T := T) (.inl (.h x))) : Has g L x :=
  s (mem_logOf g (asked_via g base p.run m (List.mem_singleton.2 rfl)) w)
theorem Noted.sub {i : Party G} {p : Y T α} (h : Noted g S i p) : logOf g (asked g (p.run.via (priv i))) ⊆ S.2 := fun a ha => by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha; exact h z (List.mem_filter.1 hz).1 (List.mem_filter.1 hz).2
theorem Noted.has {i : Party G} {p : Y T α} {x : Point G} (h : Noted g S i p) (m : .h x ∈ asked (reads g i) p.run)
    (w : watch (T := T) (.inl (.h x))) : Has g S.2 x := has_of h.sub m w
theorem Noted.mac {i : Party G} {p : Y T α} {k gid j x} (h : Noted g S i p) (m : .h (.mac k gid j x) ∈ asked (reads g i) p.run) :
    Logged g S (.inr (.seed i (.mac gid j x))) := h _ (asked_via g (priv i) p.run m (List.mem_singleton.2 rfl)) rfl
def Viewed (g : (z : Ora T ⊕ Cell G) → Below T z) (L : Seen (Below T)) (V : Dig) (k : ℕ) (es : Party G → Entry G) : Prop :=
  Has g L (.view V k ((parties G).map fun j => at' g (.entry (es j))) []) ∧ ∀ j, Has g L (.entry (es j))
theorem Viewed.mono {V k es L'} (h : Viewed g L V k es) (s : L ⊆ L') : Viewed g L' V k es := ⟨h.1.mono s, fun j => (h.2 j).mono s⟩
theorem Viewed.same {V V' k k' es es'} (a : Apart mark L) (h : Viewed g L V k es) (h' : Viewed g L V' k' es')
    (e : viewOf (plainly g) V k es = viewOf (plainly g) V' k' es') : V = V' ∧ k = k' ∧ es = es' := by
  have := h.1.same a h'.1 (congrArg some e)
  simp only [Point.view.injEq, List.map_inj_left, and_true] at this
  refine ⟨this.1, this.2.1, funext fun j => ?_⟩
  simpa using (h.2 j).same a (h'.2 j) (congrArg some (this.2.2 j (List.mem_finRange j)))
theorem Noted.viewed {i : Party G} {p : Y T α} {V k es} (h : Noted g S i p)
    (s : asked (reads g i) (view (T := T) V k es).run ⊆ asked (reads g i) p.run) : Viewed g S.2 V k es :=
  ⟨h.has (s (asked_view _ V k es).1) rfl, fun j => h.has (s ((asked_view _ V k es).2 j)) rfl⟩

theorem Chain.nth {p i a l now} (h : Chain g S p i a l now) {k : ℕ} {x : Repair.Run G × Reply G × Message G × Dig} (e : l[k]? = some x) : Noted g S i (plan p i x.1 x.2.1) ∧
    (Hop.eval (reads g i) (plan p i x.1 x.2.1).run).map (·.2) = some x.2.2.2 ∧ ∃ b, Hop.eval (reads g i) (x.1.step p 0 i x.2.1).run = some (x.2.2.1, b) ∧
    (∀ y, l[k + 1]? = some y → b = some y.1) ∧ (l[k + 1]? = none → now = none ∨ now = b) := by
  induction l generalizing a k with
  | nil => cases e
  | cons y l ih =>
    obtain ⟨-, h1, h2, b, h3, h4⟩ := h
    cases k with
    | succ k => exact ih h4 e
    | zero =>
      obtain rfl : y = x := by simpa using e
      refine ⟨h1, h2, b, h3, fun z hz => ?_, fun hz => ?_⟩ <;> cases l
      · cases hz
      · obtain rfl : _ = z := by simpa using hz
        exact h4.1
      · exact h4
      · cases hz

variable (g S) (p : Description G) (q : Past G)
structure At₁ (e₁ : Party G → FirstEntry) (s₂ : G.W.identity.Sig) : Prop where
  nth : q.steps[0]? = some (.one q.sigma q.rs q.one, .one e₁, .two (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p e₁), s₂), 0)
  test : Test₁ (plainly g) p q.i q.one e₁
  viewed : Viewed g S.2 (at' g (.description p)) 1 fun j => .one (e₁ j)
  entry : Has g S.2 (.entry (.two (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p e₁))))
  flight : Has g S.2 (.round (view₁ (plainly g) p e₁) 2 (number q.i) (at' g (.entry (.two (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p e₁))))))
def inst₂ (e₁ : Party G → FirstEntry) (s₂ : G.W.identity.Sig) : Repair.Run G :=
  .two q.sigma q.rs (view₁ (plainly g) p e₁) e₁ (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p e₁), s₂)
def v₂ (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) : Dig := view₂ (plainly g) (view₁ (plainly g) p e₁) fun j => (e₂ j).1
def tossOf (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) : Key × Dig := at' g (.rho (view₁ (plainly g) p e₁) fun j => (e₂ j).1.coin)
def outs (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) : List (Parcel G × Dig × Dig) :=
  (above q.i).map fun j => outOf (plainly g) q.i q.sigma q.rs (v₂ g p e₁ e₂) j (e₂ j).1.ek
def third (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (E : List (Fin 64 × Pair)) : ThirdEntry G :=
  thirdOf (plainly g) q.i q.sigma q.rs (v₂ g p e₁ e₂) (tossOf g p e₁ e₂).1 (tossOf g p e₁ e₂).2 (fun j => (e₂ j).1) E
def gave (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (j : Party G) : Dig :=
  ((outs g p q e₁ e₂)[(above q.i).idxOf j]?.map (·.2.2)).getD 0
def inst₃ (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (E : List (Fin 64 × Pair)) : Repair.Run G :=
  .three q.sigma q.rs (view₁ (plainly g) p e₁) (v₂ g p e₁ e₂) e₁ (tossOf g p e₁ e₂).1 (tossOf g p e₁ e₂).2 (gave g p q e₁ e₂) (third g p q e₁ e₂ E)
structure At₂ (e₁ : Party G → FirstEntry) (s₂ : G.W.identity.Sig) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (E : List (Fin 64 × Pair)) : Prop where
  one : At₁ g S p q e₁ s₂
  nth : q.steps[1]? = some (inst₂ g p q e₁ s₂, .two e₂, .three (third g p q e₁ e₂ E) ((outs g p q e₁ e₂).map (·.1)) (E.map (·.1)), 0)
  test : Test₂ (plainly g) p q.i (view₁ (plainly g) p e₁) e₁ (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p e₁), s₂) e₂
  pieces : piecesOf (reads g q.i) q.i q.rs (tossOf g p e₁ e₂).2 = some E
  viewed : Viewed g S.2 (view₁ (plainly g) p e₁) 2 fun j => .two (e₂ j).1
  noted : Noted g S q.i (plan p q.i (inst₂ g p q e₁ s₂) (.two e₂))
def gots (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (z : Party G → Parcel G) : List (List Key × Dig) :=
  (below q.i).map fun j => gotOf (plainly g) q.i q.sigma (view₁ (plainly g) p e₁) (v₂ g p e₁ e₂) j (z j)
def inst₄ (e₁ : Party G → FirstEntry) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (e₃ : Party G → ThirdEntry G) (z : Party G → Parcel G) : Repair.Run G :=
  .four q.sigma q.rs (v₂ g p e₁ e₂) (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) (tossOf g p e₁ e₂).1 (tossOf g p e₁ e₂).2 e₃
    (fun j => ((gots g p q e₁ e₂ z)[j.val]?.map (·.2)).getD (gave g p q e₁ e₂ j)) (fun j => ((gots g p q e₁ e₂ z)[j.val]?.map (·.1)).getD [])
    (siAt (plainly g) q.i q.rs (v₂ g p e₁ e₂))
structure At₃ (e₁ : Party G → FirstEntry) (s₂ : G.W.identity.Sig) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (E : List (Fin 64 × Pair))
    (e₃ : Party G → ThirdEntry G) (z : Party G → Parcel G) : Prop where
  two : At₂ g S p q e₁ s₂ e₂ E
  nth : q.steps[2]? = some (inst₃ g p q e₁ e₂ E, .three e₃ z, .four (siAt (plainly g) q.i q.rs (v₂ g p e₁ e₂)), 0)
  test : Test₃ (plainly g) p q.i q.sigma (view₁ (plainly g) p e₁) (v₂ g p e₁ e₂) e₁ (third g p q e₁ e₂ E) e₃ z
  viewed : Viewed g S.2 (v₂ g p e₁ e₂) 3 fun j => .three (e₃ j)
  noted : Noted g S q.i (plan p q.i (inst₃ g p q e₁ e₂ E) (.three e₃ z))
structure At₄ (e₁ : Party G → FirstEntry) (s₂ : G.W.identity.Sig) (e₂ : Party G → SecondEntry G × G.W.identity.Sig) (E : List (Fin 64 × Pair))
    (e₃ : Party G → ThirdEntry G) (z : Party G → Parcel G) (e₄ : Party G → Option Seed) (V : Dig) (P : Public G) (b : Box) (x : G.W.identity.Sig)
    (gid : Dig) (secret : Bytes) : Prop where
  three : At₃ g S p q e₁ s₂ e₂ E e₃ z
  nth : q.steps[3]? = some (inst₄ g p q e₁ e₂ e₃ z, .four e₄, .certification V P (b, x), gid)
  test : Test₄ (plainly g) q.i (v₂ g p e₁ e₂) e₃ (siAt (plainly g) q.i q.rs (v₂ g p e₁ e₂)) e₄
  view : V = view₄ (plainly g) (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) e₄
  pub : P = publicOf (plainly g) (v₂ g p e₁ e₂) (tossOf g p e₁ e₂).1 (tossOf g p e₁ e₂).2 e₃ e₄
  gid' : gid = gidOf (plainly g) p V P
  secret' : secret = flat (secretOf (plainly g) q.i q.rs fun j => ((gots g p q e₁ e₂ z)[j.val]?.map (·.1)).getD [])
  box : b = boxOf (reads g q.i) q.i 0 gid secret
  load : ∃ y h, Hop.eval (reads g q.i) (unbox (T := T) 0 gid (number q.i) b).run = some y ∧ Hop.eval (reads g q.i) (load (T := T) P q.i (keys y)).run = some h
  ids : ∃ y, Hop.eval (reads g q.i) (unbox (T := T) 0 gid (number q.i) b).run = some y ∧ ∀ C ∈ held q.i,
    let s := if q.i ∈ C.1 then 0 else (keys y).getD ((held q.i).idxOf C) 0
    Has g S.2 (.pieceKey s P.sid C) ∧ P.id C = some (at' g (.pieceKey s P.sid C)).2
  viewed : Viewed g S.2 (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) 4 fun j => .four (e₄ j)
  group : Has g S.2 (.group (at' g (.description p)) V (at' g (.publicValues P))) ∧ Has g S.2 (.publicValues P)
  sealed : Has g S.2 (.certify gid (number q.i) b)
  mac : Logged g S (.inr (.seed q.i (.mac gid (number q.i) secret))) ∧ b.2 = g (.inr (.seed q.i (.mac gid (number q.i) secret)))
  last : q.steps.length = 4
variable {g S p q} {now : Option (Repair.Run G)} (c : Chain g S p q.i (some (.one q.sigma q.rs q.one)) q.steps now)
include c
theorem Chain.ran {k : ℕ} {a r m d} (e : q.steps[k]? = some (a, r, m, d)) :
    Ran (reads g q.i) (asked (reads g q.i) (plan (T := T) p q.i a r).run) (plan p q.i a r) := by
  obtain ⟨-, d, -⟩ := c.nth e
  exact .of (by cases h : Hop.eval (reads g q.i) (plan (T := T) p q.i a r).run <;> simp_all)
theorem Chain.at₁ {x} (e : q.steps[0]? = some x) :
    ∃ e₁ s₂, At₁ g S p q e₁ s₂ ∧ (∀ y, q.steps[1]? = some y → y.1 = inst₂ g p q e₁ s₂) ∧ (q.steps[1]? = none → now = none ∨ now = some (inst₂ g p q e₁ s₂)) := by
  obtain ⟨n, d, b, s, y, z⟩ := c.nth e
  obtain ⟨a, r, m, k⟩ := x
  obtain rfl : .one q.sigma q.rs q.one = a := by
    cases h : q.steps with
    | nil => rw [h] at e; cases e
    | cons x l => rw [h] at e c; obtain rfl : x = _ := by simpa using e
                  exact Option.some.inj c.1
  have u := c.ran e
  cases r <;> try cases s
  rename_i e₁
  dsimp only at s d n
  rw [step_one] at s; rw [plan_one] at d
  split_ifs at s d with t
  obtain ⟨s₂, -, s⟩ := Option.map_eq_some_iff.1 s
  cases s; cases d
  obtain ⟨-, u1, u2, u3⟩ := ran_one u
  exact ⟨e₁, s₂, ⟨e, t, n.viewed u1.2, n.has u2 rfl, n.has u3 rfl⟩, fun w hw => (Option.some.inj (y w hw)).symm, z⟩
omit c in
theorem nth_prev {β : Type} {l : List β} {k x} (e : l[k + 1]? = some x) : ∃ y, l[k]? = some y :=
  ⟨l[k]'(by have := (List.getElem?_eq_some_iff.1 e).1; omega), List.getElem?_eq_getElem _⟩
theorem Chain.at₂ {x} (e : q.steps[1]? = some x) : ∃ e₁ s₂ e₂ E, At₂ g S p q e₁ s₂ e₂ E ∧
    (∀ y, q.steps[2]? = some y → y.1 = inst₃ g p q e₁ e₂ E) ∧ (q.steps[2]? = none → now = none ∨ now = some (inst₃ g p q e₁ e₂ E)) := by
  obtain ⟨_, e'⟩ := nth_prev e
  obtain ⟨e₁, s₂, h, h', -⟩ := c.at₁ e'
  obtain ⟨n, d, b, s, y, z⟩ := c.nth e
  obtain ⟨a, r, m, k⟩ := x
  obtain rfl : a = _ := h' _ e
  have u := c.ran e
  unfold inst₂ at s d u
  cases r <;> try cases s
  rename_i e₂
  dsimp only at s d n
  simp only [plan, eval_optionMap, s, Option.map_some] at d
  rw [step_two] at s
  dsimp only at s
  split_ifs at s with t
  obtain ⟨E, hE, s⟩ := Option.map_eq_some_iff.1 s
  cases s; cases d
  exact ⟨e₁, s₂, e₂, E, ⟨h, e, t, hE, n.viewed (ran_two u).2.1.2, n⟩, fun w hw => (Option.some.inj (y w hw)).symm, z⟩
theorem Chain.at₃ {x} (e : q.steps[2]? = some x) : ∃ e₁ s₂ e₂ E e₃ z, At₃ g S p q e₁ s₂ e₂ E e₃ z ∧
    (∀ y, q.steps[3]? = some y → y.1 = inst₄ g p q e₁ e₂ e₃ z) ∧ (q.steps[3]? = none → now = none ∨ now = some (inst₄ g p q e₁ e₂ e₃ z)) := by
  obtain ⟨_, e'⟩ := nth_prev e
  obtain ⟨e₁, s₂, e₂, E, h, h', -⟩ := c.at₂ e'
  obtain ⟨n, d, b, s, y, z⟩ := c.nth e
  obtain ⟨a, r, m, k⟩ := x
  obtain rfl : a = _ := h' _ e
  have u := c.ran e
  unfold inst₃ at s d u
  cases r <;> try cases s
  rename_i e₃ w
  dsimp only at s d n
  simp only [plan, eval_optionMap, s, Option.map_some] at d
  rw [step_three] at s
  split_ifs at s with t
  cases s; cases d
  exact ⟨e₁, s₂, e₂, E, e₃, w, ⟨h, e, t, n.viewed (ran_three u).2.2, n⟩, fun w hw => (Option.some.inj (y w hw)).symm, z⟩
theorem Chain.at₄ {x} (e : q.steps[3]? = some x) : now = none ∧ ∃ e₁ s₂ e₂ E e₃ z e₄ V P b y gid secret,
    At₄ g S p q e₁ s₂ e₂ E e₃ z e₄ V P b y gid secret := by
  obtain ⟨_, e'⟩ := nth_prev e
  obtain ⟨e₁, s₂, e₂, E, e₃, w, h, h', -⟩ := c.at₃ e'
  obtain ⟨n, d, b, s, y, z⟩ := c.nth e
  obtain ⟨a, r, m, k⟩ := x
  obtain rfl : a = _ := h' _ e
  have u := c.ran e
  unfold inst₄ at s d u
  cases r <;> try cases s
  rename_i e₄
  dsimp only at s d n
  obtain ⟨u1, u2⟩ := ran_four u
  obtain ⟨v1, -, v2, v3⟩ := ran_reach u1
  rw [step_four] at s; rw [plan_four] at d
  obtain ⟨x, hx, s⟩ := Option.bind_eq_some_iff.1 s
  obtain ⟨y₀, hy₀, hl⟩ := ran_four_load u hx
  obtain ⟨u2, u3⟩ := u2 x hx
  obtain ⟨y', hy, s⟩ := Option.bind_eq_some_iff.1 s
  obtain ⟨hd, hh, s⟩ := Option.bind_eq_some_iff.1 s
  split_ifs at s with cv
  obtain ⟨sg, -, s⟩ := Option.map_eq_some_iff.1 s
  rw [hx, Option.bind_some] at d; dsimp only at d; rw [hy, Option.bind_some, hh, Option.bind_some, if_pos cv] at d
  rw [eval_reach] at hx
  split_ifs at hx with t
  cases hx; cases s; cases d
  have l : q.steps[4]? = none := by cases k : q.steps[4]? with | none => rfl | some v => cases y v k
  refine ⟨(z l).elim id id, e₁, s₂, e₂, E, e₃, w, e₄, _, _, _, sg, _, _, h, e, t, rfl, rfl, rfl, rfl, rfl, ⟨_, _, hy, hh⟩,
    ⟨y₀, hy₀, fun C hC => ⟨n.has (ran_load hl hC).1 rfl, (ran_load hl hC).2⟩⟩, n.viewed v1.2, ⟨n.has v3 rfl, n.has v2 rfl⟩, n.has u3 rfl, ⟨n.mac u2, rfl⟩, ?_⟩
  have := (List.getElem?_eq_some_iff.1 e).1; have := List.getElem?_eq_none_iff.1 l; omega
theorem Chain.short : q.steps.length ≤ 4 := by
  by_contra h
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, a⟩ := c.at₄ (List.getElem?_eq_getElem (by omega : 3 < q.steps.length))
  have := a.last; omega
theorem Chain.place {x} (m : x ∈ q.steps) : q.steps[match x.1 with | .one .. => 0 | .two .. => 1 | .three .. => 2 | .four .. => 3]? = some x := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem m
  have l := (List.getElem?_eq_some_iff.1 hk).1; have := c.short
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · obtain ⟨_, _, a, -⟩ := c.at₁ hk; obtain rfl := Option.some.inj (hk.symm.trans a.nth); exact hk
  · obtain ⟨_, _, _, _, a, -⟩ := c.at₂ hk; obtain rfl := Option.some.inj (hk.symm.trans a.nth); exact hk
  · obtain ⟨_, _, _, _, _, _, a, -⟩ := c.at₃ hk; obtain rfl := Option.some.inj (hk.symm.trans a.nth); exact hk
  · obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, a⟩ := c.at₄ hk; obtain rfl := Option.some.inj (hk.symm.trans a.nth); exact hk
theorem Chain.sealed {a r V P b x gid} (m : (a, r, .certification V P (b, x), gid) ∈ q.steps) :
    now = none ∧ ∃ e₁ s₂ e₂ E e₃ z e₄ secret, At₄ g S p q e₁ s₂ e₂ E e₃ z e₄ V P b x gid secret := by
  have hk := c.place m
  cases a
  · obtain ⟨_, _, a, -⟩ := c.at₁ hk; cases hk.symm.trans a.nth
  · obtain ⟨_, _, _, _, a, -⟩ := c.at₂ hk; cases hk.symm.trans a.nth
  · obtain ⟨_, _, _, _, _, _, a, -⟩ := c.at₃ hk; cases hk.symm.trans a.nth
  · obtain ⟨n, e₁, s₂, e₂, E, e₃, z, e₄, _, _, _, _, _, secret, a⟩ := c.at₄ hk
    have := Option.some.inj (hk.symm.trans a.nth); simp only [Prod.mk.injEq, Message.certification.injEq] at this
    obtain ⟨-, -, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := this
    exact ⟨n, e₁, s₂, e₂, E, e₃, z, e₄, secret, a⟩
theorem Chain.alive {a} (h : now = some a) : (q.steps = [] ∧ a = .one q.sigma q.rs q.one) ∨
    (q.steps.length = 1 ∧ ∃ e₁ s₂, At₁ g S p q e₁ s₂ ∧ a = inst₂ g p q e₁ s₂) ∨
    (q.steps.length = 2 ∧ ∃ e₁ s₂ e₂ E, At₂ g S p q e₁ s₂ e₂ E ∧ a = inst₃ g p q e₁ e₂ E) ∨
    q.steps.length = 3 ∧ ∃ e₁ s₂ e₂ E e₃ z, At₃ g S p q e₁ s₂ e₂ E e₃ z ∧ a = inst₄ g p q e₁ e₂ e₃ z := by
  subst h
  have := c.short
  have f {b : Repair.Run G} (h : some a = none ∨ some a = some b) : a = b := h.elim (fun h => nomatch h) Option.some.inj
  obtain k | k | k | k | k : q.steps.length = 0 ∨ q.steps.length = 1 ∨ q.steps.length = 2 ∨ q.steps.length = 3 ∨ q.steps.length = 4 := by omega
  · have k := List.length_eq_zero_iff.1 k; rw [k] at c; exact .inl ⟨k, f c⟩
  · obtain ⟨_, _, x, -, y⟩ := c.at₁ (List.getElem?_eq_getElem (by omega))
    exact .inr (.inl ⟨k, _, _, x, f (y (List.getElem?_eq_none (by omega)))⟩)
  · obtain ⟨_, _, _, _, x, -, y⟩ := c.at₂ (List.getElem?_eq_getElem (by omega))
    exact .inr (.inr (.inl ⟨k, _, _, _, _, x, f (y (List.getElem?_eq_none (by omega)))⟩))
  · obtain ⟨_, _, _, _, _, _, x, -, y⟩ := c.at₃ (List.getElem?_eq_getElem (by omega))
    exact .inr (.inr (.inr ⟨k, _, _, _, _, _, _, x, f (y (List.getElem?_eq_none (by omega)))⟩))
  · cases (c.at₄ (List.getElem?_eq_getElem (by omega))).1
end Rime.Estimates.Repair.Still.Keygen.Shell
