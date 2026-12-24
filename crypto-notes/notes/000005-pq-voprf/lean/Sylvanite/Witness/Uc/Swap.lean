import Sylvanite.Witness.Uc.Hide
/-! With verifying clients, the order of two sessions under one key is hidden in the ideal world. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {α : Type} {v : Bool} {lim : ℕ∞}

/-- Reference, tag and inputs of session `n`. -/
def dat (ss : List (Option Session)) (n : ℕ) : Option (Bytes × Bytes × List Bytes) :=
  ss[n]?.join.map fun s => (s.ref, s.tag, s.inputs)

theorem dat_closed (j n) (f : Fn) : dat (closedAt lim j f) n = dat f.sessions n := by
  unfold closedAt
  rcases hs : f.sessions[j]?.join with _ | s
  · rfl
  dsimp only
  split_ifs
  · rfl
  by_cases c : j = n
  · subst c
    have : j < f.sessions.length := by
      by_contra c; rw [List.getElem?_eq_none (by omega)] at hs; cases hs
    rw [dat, dat, hs, List.getElem?_set_self this]; rfl
  · simp [dat, List.getElem?_set_ne c]

theorem length_closed (j) (f : Fn) : (closedAt lim j f).length = f.sessions.length := by
  unfold closedAt; split
  · rfl
  · split_ifs <;> simp

theorem dat_append (ss) (a b : Option Session) (n) : dat (ss ++ [a] ++ [b]) n =
    if n = ss.length then dat [a] 0 else if n = ss.length + 1 then dat [b] 0 else dat ss n := by
  unfold dat
  split_ifs with c c'
  · subst c; simp
  · subst c'; simp
  · by_cases c'' : n < ss.length
    · simp [List.getElem?_append_left, c'']
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem dat_begun {f : Fn} {k t x r d} (h : dat [begun f k t x r] 0 = some d) :
    ∃ ref, f.held[k]?.join = some ref ∧ d = (ref, t, x) := by
  unfold begun at h
  rcases hk : f.held[k]?.join with _ | ref <;> rw [hk] at h
  · cases h
  · cases r <;> cases h; exact ⟨_, rfl, rfl⟩

/-- The values of the key's own function. -/
def vals (W : World Q R O) (F : Point → O) (f : Fn) (d : Bytes × Bytes × List Bytes) :=
  d.2.2.map fun x => W.bytes (F (f.index d.1 none, d.2.1, x))

structure Kept (W : World Q R O) (F : Point → O) (y : ℕ → Option (List Bytes)) (f : Fn) : Prop where
  held : ∀ n d, dat f.sessions n = some d → some d.1 ∈ f.held
  out : ∀ n ys, y n = some ys → ∃ d, dat f.sessions n = some d ∧ ys = vals W F f d

structure Cross (ss ss' : List (Option Session)) : Prop where
  even : Even ss.length
  one : ∀ j d d', dat ss (2 * j) = some d → dat ss' (2 * j + 1) = some d' → d = d'
  two : ∀ j d d', dat ss (2 * j + 1) = some d → dat ss' (2 * j) = some d' → d = d'

structure Turned (F : Point → O) (s s' : (ℕ → Option (List Bytes)) × X.σ × Fn) : Prop where
  blind : Blind X s s'
  left : Kept W F s.1 s.2.2
  right : Kept W F s'.1 s'.2.2
  some : ∀ n, (s.1 n).isSome = (s'.1 n).isSome
  cross : Cross s.2.2.sessions s'.2.2.sessions

/-- Held references stay held and keep their owner. -/
def Ext (f g : Fn) : Prop := ∀ r, some r ∈ f.held → some r ∈ g.held ∧ g.owner r = f.owner r

theorem Kept.ext {F y} {f g : Fn} (h : Kept W F y f) (e : Ext f g)
    (hd : ∀ n d, dat f.sessions n = some d → dat g.sessions n = some d)
    (hh : ∀ n d, dat g.sessions n = some d → dat f.sessions n = some d ∨ some d.1 ∈ g.held) :
    Kept W F y g where
  held n d hn := (hh n d hn).elim (fun c => (e _ (h.held n d c)).1) id
  out n ys hy := by
    obtain ⟨d, h1, rfl⟩ := h.out n ys hy
    exact ⟨d, hd n d h1, by simp only [vals, Fn.index, (e _ (h.held n d h1)).2]⟩

section run
variable {τ : Type} {h : ∀ q : W.M.E ⊕ (Q ⊕ Point), τ → PMF (SumR W.M.RE (SumR R fun _ => O) q × τ)}
  {F : Point → O} (hF : ∀ p t, h (.inr (.inr p)) t = PMF.pure (F p, t))

def Ends {β} (c : W.M.Prog β) (P : β → Prop) : Prop :=
  ∀ u, ∀ o ∈ (c.run h u).support, P o.1

theorem Ends.bind {β γ} {c : W.M.Prog β} {k : β → W.M.Prog γ} {P}
    (hk : ∀ a, Ends (h := h) (k a) P) : Ends (h := h) (c >>= k) P := fun u o ho => by
  rw [run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, -, ho⟩ := ho
  exact hk _ _ _ ho

theorem Ends.pure {β} {a : β} {P : β → Prop} (ha : P a) : Ends (h := h) (.pure a) P :=
  fun u o ho => by simp at ho; subst ho; exact ha

theorem plain_ext {q : Call free} (hq : q.Plain) (t : X.σ) (f : Fn) :
    Ends (h := h) (functionality S X v lim q (t, f)) fun o => Ext f o.2.2 := by
  have same : ∀ g : Fn, g.held = f.held → g.keys = f.keys → Ext f g := fun g a b r hr =>
    ⟨a ▸ hr, by simp [Fn.owner, b]⟩
  have gr : ∀ (g : Fn) pre n i t r, (g.grant pre n i t r).held = g.held ∧ (g.grant pre n i t r).keys = g.keys :=
    fun g pre n i t r => by unfold Fn.grant; split_ifs <;> exact ⟨rfl, rfl⟩
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  case cli.start => exact hq.elim
  case cli.finish => exact hq.elim
  case key =>
    simp only [functionality, sim_eq, map_def, bind_assoc', pure_bind', pure_def]
    refine .bind fun o => .pure fun r hr => ⟨hr, ?_⟩
    simp only [Fn.owner, List.idxOf?, List.findIdx?_append]
    rcases List.findIdx? _ f.keys with _ | i
    · rcases o.1.2 with _ | k
      · simp
      · simp only [Option.filter]
        split_ifs with c
        · simp only [decide_eq_true_eq] at c
          have : k.2 ≠ r := fun e => c.2.1 (e ▸ hr)
          simp [this]
        · simp
    · rfl
  case cli.load =>
    simp only [functionality, sim_eq, map_def, bind_assoc', pure_bind', pure_def]
    exact .bind fun o => .pure fun r hr => ⟨List.mem_append_left _ hr, rfl⟩
  case hash => exact .bind fun _ => .pure (same _ rfl rfl)
  all_goals
    simp only [functionality]
    split_ifs
    · exact .pure (same _ rfl rfl)
    simp only [sim_eq, map_def, bind_assoc', pure_bind', pure_def]
    refine .bind fun o => ?_
  · exact .pure (same _ rfl rfl)
  · exact .pure (same _ rfl rfl)
  · split_ifs
    · exact .pure (same _ rfl rfl)
    · exact .bind fun _ => .pure (same _ (gr ..).1 (gr ..).2)
  · split_ifs
    · exact .pure (same _ rfl rfl)
    · exact .bind fun _ => .pure (same _ rfl rfl)
  · split_ifs
    · exact .bind fun _ => .bind fun _ => .pure (same _ rfl rfl)
    · exact .bind fun _ => .pure (same _ rfl rfl)

theorem Kept.append {F y} {f : Fn} (H : Kept W F y f) (tk k t x x' r r') :
    Kept W F y { f with
      tickets := tk, sessions := f.sessions ++ [begun f k t x r] ++ [begun f k t x' r'] } := by
  refine H.ext (fun _ a => ⟨a, rfl⟩) (fun n d a => ?_) fun n d a => ?_
  · have : n < f.sessions.length := by
      by_contra c; simp [dat, List.getElem?_eq_none (not_lt.1 c)] at a
    rw [dat_append, if_neg (by omega), if_neg (by omega)]; exact a
  · have held : ∀ {x r}, dat [begun f k t x r] 0 = some d → some d.1 ∈ f.held := fun a => by
      obtain ⟨ref, h1, rfl⟩ := dat_begun a
      exact List.mem_of_getElem? (Option.join_eq_some_iff.1 h1)
    rw [dat_append] at a
    split_ifs at a
    exacts [.inr (held a), .inr (held a), .inl a]

theorem Cross.append {f : Fn} {ss} (H : Cross f.sessions ss) (hl : ss.length = f.sessions.length)
    (k t x₀ x₁ r r') : Cross (f.sessions ++ [begun f k t x₀ r] ++ [begun f k t x₁ r'])
      (ss ++ [begun f k t x₁ r] ++ [begun f k t x₀ r']) := by
  obtain ⟨m, hm⟩ := H.even
  have eq : ∀ {x r r' d d'}, dat [begun f k t x r] 0 = some d → dat [begun f k t x r'] 0 = some d' →
      d = d' := fun a b => by
    obtain ⟨_, h1, rfl⟩ := dat_begun a
    obtain ⟨_, h2, rfl⟩ := dat_begun b
    cases h1.symm.trans h2; rfl
  refine ⟨⟨m + 1, by simp; omega⟩, fun j d d' a b => ?_, fun j d d' a b => ?_⟩ <;>
    rw [dat_append] at a b <;> split_ifs at a b <;>
    first | omega | exact eq a b | exact H.one j d d' a b | exact H.two j d d' a b

theorem req_tail {F y y' t₀ f ss} (H : Turned X F (y, t₀, f) (y', t₀, { f with sessions := ss }))
    {x₀ x₁} (c : SameLengths x₀ x₁) (k tag) (a : List Leak × Option Bytes) (t tk) (u : τ) :
    Lift (Alike (Turned X F)) 0
      (((fun o => ((a, o.1), y, o.2)) <$> functionality (free := free) S X true lim
        (.cli (.start k tag x₁)) (t, { f with
          tickets := tk, sessions := f.sessions ++ [begun f k tag x₀ a.2] })).run h u)
      (((fun o => ((a, o.1), y', o.2)) <$> functionality (free := free) S X true lim
        (.cli (.start k tag x₀)) (t, { f with
          tickets := tk, sessions := ss ++ [begun f k tag x₁ a.2] })).run h u) := by
  have hs : f.sessions.map (Option.map Session.erase) = ss.map (Option.map Session.erase) :=
    congrArg Fn.sessions H.blind.2
  have hl : ss.length = f.sessions.length := by simpa using (congrArg List.length hs).symm
  have e₁ : Fn.erase { f with tickets := tk, sessions := ss ++ [begun f k tag x₁ a.2] } =
      Fn.erase { f with tickets := tk, sessions := f.sessions ++ [begun f k tag x₀ a.2] } := by
    simp only [Fn.erase, List.map_append, hs, List.map_singleton, begun_erase f k tag c]
  rw [start_erase S X k tag x₁, start_erase S X k tag x₀, zeroed_eq c, e₁]
  simp only [run_map, PMF.map_comp]
  refine Lift.of_map _ _ _ fun o _ => ⟨rfl, ⟨⟨rfl, ?_⟩, H.left.append .., H.right.append ..,
    H.some, H.cross.append hl ..⟩, rfl⟩
  simp only [Function.comp, Fn.erase, List.map_append, hs, List.map_singleton,
    begun_erase f k tag c]
  exact congrArg (fun z => ({ f with tickets := _, sessions := _ ++ [z] } : Fn))
    (begun_erase f k tag c _).symm

theorem settled_true (j r) (t : X.σ) (f : Fn) : Ends (h := h) (settled S X true lim j r t f)
    fun o => ∀ is ∈ o.1.2, ∃ s ∈ f.sessions[j]?.join, is = s.inputs.map fun _ => f.index s.ref none := by
  unfold settled
  rcases f.sessions[j]?.join with _ | s
  · exact .pure (by simp)
  dsimp only
  split_ifs with c c'
  · exact .pure (by simp)
  · refine .bind fun o => .pure ?_
    dsimp only
    rcases hs : Fn.settle S.reqId { f with tickets := o.2.2 } true s r o.1.2 with _ | ⟨is, g⟩
    · simp
    · rintro _ ⟨⟩; exact ⟨s, rfl, (settle_true hs :)⟩
  · exact .bind fun o => .pure (by simp)

theorem Kept.fin {F y} {f : Fn} (H : Kept W F y f) (n tk rj) (is : Option (List Index))
    (hi : ∀ l ∈ is, ∃ s ∈ f.erase.sessions[n]?.join, l = s.inputs.map fun _ => f.index s.ref none) :
    Kept W F (if (is.map (outputs W F f n)).isSome then
        Function.update y n (is.map (outputs W F f n)) else y)
      { f with tickets := tk, rejected := rj, sessions := closedAt lim n f } := by
  have K : Kept W F y { f with tickets := tk, rejected := rj, sessions := closedAt lim n f } :=
    H.ext (fun _ a => ⟨a, rfl⟩) (fun m d a => (dat_closed ..).trans a)
      fun m d a => .inl ((dat_closed ..).symm.trans a)
  rcases is with _ | l
  · exact K
  refine ⟨K.held, fun m ys hy => ?_⟩
  rw [if_pos (by rfl)] at hy
  by_cases c : m = n
  swap
  · exact K.out m ys (by rwa [Function.update_of_ne c] at hy)
  subst c
  rw [Function.update_self] at hy
  obtain ⟨s', h1, rfl⟩ := hi l rfl
  rw [get_erase] at h1
  obtain ⟨s, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨(s.ref, s.tag, s.inputs), (dat_closed ..).trans (by simp [dat, h2]), ?_⟩
  cases hy
  simp only [outputs, h2, Option.elim, vals, Session.erase, zeroed, List.map_map, List.zip_eq_zipWith,
    List.zipWith_map_left, List.zipWith_self]
  rfl

theorem Turned.shown {F s s'} (H : Turned X F s s') (j) :
    Scheme.inOrder false (s.1 (2 * j)) (s.1 (2 * j + 1)) =
      Scheme.inOrder true (s'.1 (2 * j)) (s'.1 (2 * j + 1)) := by
  have a := H.some (2 * j)
  have b := H.some (2 * j + 1)
  obtain ⟨ss, e, -⟩ := erase_cases H.blind.2
  have hv : ∀ d, vals W F s'.2.2 d = vals W F s.2.2 d := fun d => by rw [e]; rfl
  rcases h1 : s.1 (2 * j) with _ | y₁ <;> rcases h2 : s.1 (2 * j + 1) with _ | y₂ <;>
    rcases h3 : s'.1 (2 * j) with _ | y₃ <;> rcases h4 : s'.1 (2 * j + 1) with _ | y₄ <;>
    simp only [h1, h2, h3, h4, Option.isSome, Bool.false_eq_true, Bool.true_eq_false] at a b <;>
    try rfl
  obtain ⟨d₁, p₁, rfl⟩ := H.left.out _ _ h1
  obtain ⟨d₂, p₂, rfl⟩ := H.left.out _ _ h2
  obtain ⟨d₃, p₃, rfl⟩ := H.right.out _ _ h3
  obtain ⟨d₄, p₄, rfl⟩ := H.right.out _ _ h4
  cases H.cross.one j _ _ p₁ p₄
  cases H.cross.two j _ _ p₂ p₃
  simp [Scheme.inOrder, hv]

theorem fin_tail {F y y' t₀ f ss} (H : Turned X F (y, t₀, f) (y', t₀, { f with sessions := ss }))
    (n j) (l : List Leak) (is : Option (List Index)) (t tk rj) (u : τ)
    (hi : ∀ l ∈ is, ∃ s ∈ f.erase.sessions[n]?.join, l = s.inputs.map fun _ => f.index s.ref none) :
    let o := is.map (outputs W F f n)
    let o' := is.map (outputs W F { f with sessions := ss } n)
    let z := if o.isSome then Function.update y n o else y
    let z' := if o'.isSome then Function.update y' n o' else y'
    Alike (Turned X F) (((l, o.isSome, Scheme.inOrder false (z (2 * j)) (z (2 * j + 1))), z, t,
        { f with tickets := tk, rejected := rj, sessions := closedAt lim n f }), u)
      (((l, o'.isSome, Scheme.inOrder true (z' (2 * j)) (z' (2 * j + 1))), z', t, { f with
        tickets := tk, rejected := rj, sessions := closedAt lim n { f with sessions := ss } }), u) := by
  intro o o' z z'
  have e : f.erase = Fn.erase { f with sessions := ss } := H.blind.2
  have T : Turned X F (z, t, { f with tickets := tk, rejected := rj, sessions := closedAt lim n f })
      (z', t, { f with
        tickets := tk, rejected := rj, sessions := closedAt lim n { f with sessions := ss } }) := by
    refine ⟨⟨rfl, by simp only [Fn.erase, closed_erase e n]⟩, H.left.fin n tk rj is hi,
      H.right.fin n tk rj is (e ▸ hi), fun m => ?_, ?_, fun j d d' a b => ?_, fun j d d' a b => ?_⟩
    · cases is
      · exact H.some m
      · by_cases c : m = n
        · subst c; simp [z, z', o, o']
        · simpa [z, z', o, o', c] using H.some m
    · exact (length_closed n f).symm ▸ H.cross.even
    · exact H.cross.one j d d' ((dat_closed ..).symm.trans a) ((dat_closed ..).symm.trans b)
    · exact H.cross.two j d d' ((dat_closed ..).symm.trans a) ((dat_closed ..).symm.trans b)
  exact ⟨Prod.ext rfl (Prod.ext (by simp [o, o']) (T.shown X j)), T, rfl⟩

include hF in
theorem swap_step (q) (y y') (t : X.σ) (f : Fn) (ss) (u : τ)
    (H : Turned X F (y, t, f) (y', t, { f with sessions := ss })) :
    Lift (Alike (Turned X F)) 0 ((wrapStep (free := free) S X true lim (swap false) q (y, t, f)).run h u)
      ((wrapStep S X true lim (swap true) q (y', t, { f with sessions := ss })).run h u) := by
  have e : f.erase = Fn.erase { f with sessions := ss } := H.blind.2
  have hs : f.sessions.map (Option.map Session.erase) = ss.map (Option.map Session.erase) :=
    congrArg Fn.sessions e
  have hl : ss.length = f.sessions.length := by simpa using (congrArg List.length hs).symm
  rcases q with q | ⟨q, hq⟩ | ⟨k, tag, x₀, x₁⟩ | ⟨j, b, r⟩
  · simp only [wrapStep, sim_eq, run_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun c _ => ⟨rfl, ⟨⟨rfl, (by simp only [Function.comp, Fn.erase, hs])⟩,
      ⟨H.left.held, H.left.out⟩, ⟨H.right.held, H.right.out⟩, H.some, H.cross⟩, rfl⟩
  · simp only [wrapStep, swap, call, sim_map, sim_ask, idealStep]
    rw [plain_erase S X hq t f, plain_erase S X hq t { f with sessions := ss }, ← e]
    simp only [run_map, PMF.map_comp]
    refine Lift.of_map _ _ _ fun c hc => ?_
    have x := plain_ext S X hq t f.erase u c hc
    exact ⟨rfl, ⟨⟨rfl, erase_with rfl hs⟩, H.left.ext x (fun _ _ a => a) fun _ _ a => .inl a,
      H.right.ext x (fun _ _ a => a) fun _ _ a => .inl a, H.some, H.cross⟩, rfl⟩
  · simp only [wrapStep, swap]
    dsimp only [cond]
    by_cases c : SameLengths x₀ x₁
    swap
    · simp only [if_pos c]; exact Lift.pure ⟨rfl, H, rfl⟩
    simp only [if_neg (not_not.2 c), call, sim_bind, sim_ask, idealStep, pure_def, sim_pure]
    rw [start_erase S X k tag x₀ t f, start_erase S X k tag x₁ t { f with sessions := ss }, ← e,
      zeroed_eq c]
    simp only [run_map, run_bind, PMF.bind_map, PMF.map_bind]
    refine Lift.bind_same _ fun o _ => ?_
    dsimp only [Function.comp]
    have := req_tail S X (free := free) (lim := lim) (h := h) H c k tag o.1.1 o.1.2.1 o.1.2.2.tickets o.2
    simp only [run_map] at this
    simp only [run_pure, PMF.map_bind, PMF.pure_map]
    exact this
  · simp only [wrapStep, swap, call, sim_bind, sim_ask, idealStep, pure_def, sim_pure, run_map,
      run_bind]
    rw [finish_erase S X hF, finish_erase S X hF, ← e]
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, run_pure, PMF.pure_map]
    refine Lift.bind_same _ fun o ho => Lift.pure ?_
    have hi := settled_true S X _ r t f.erase u o ho
    exact fin_tail X H (2 * j + b.toNat) j _ o.1.1.2 _ _ _ _ hi
end run

/-- With verifying clients, the ideal world hides which of two sessions has which inputs. -/
theorem ideal_swap {ok} (hW : W.M.Pointwise ok) (A : M.Adv (SwapQ free) (SwapQ.Ans R Leak) α) :
    ideal S X true lim (swapped false A) = ideal S X true lim (swapped true A) :=
  ideal_wrap_eq S X hW (Turned X) (fun _ => ⟨⟨rfl, rfl⟩, ⟨by simp [dat], by simp⟩,
    ⟨by simp [dat], by simp⟩, fun _ => rfl, ⟨by simp, by simp [dat], by simp [dat]⟩⟩) (by
    rintro τ h F hF q ⟨y, t, f⟩ ⟨y', t', f'⟩ u H
    obtain ⟨ss, rfl, -⟩ := erase_cases (f := f) (f' := f') H.blind.2
    obtain rfl : t = t' := H.blind.1
    exact swap_step S X hF q y y' t f ss u H) A

theorem real_swap {ok} (hW : W.M.Pointwise ok) (A : M.Adv (SwapQ free) (SwapQ.Ans R Leak) Bool) :
    adv (real S lim (swapped false A)) (real S lim (swapped true A)) ≤
      ucAdv S X true lim (swapped false A) + ucAdv S X true lim (swapped true A) :=
  real_adv_le S X (ideal_swap S X hW A)

end Sylvanite.Final.Uc
