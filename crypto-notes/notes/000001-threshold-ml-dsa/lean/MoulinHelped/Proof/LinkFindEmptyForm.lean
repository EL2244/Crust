import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.CallFlowLists
import MoulinHelped.Proof.CallFormAll
import MoulinHelped.Proof.CallWalkEnd
import MoulinHelped.Proof.LinkFindEmptyWide
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep MoulinHelped.Linking.Empty
variable {G : Setup} {g : Fix'} {t : Task G} {i j : Party G} {γ : List (Got G)} {l : Link G} {M : Party G → Parts G} {word : Bytes}

def At (K : ℕ) : Stage G → ℕ → Prop
  | .first, n => n = 0 | .deal, n => n = 1 | .squares, n => n = 2
  | .shows _ f c _, n => 3 ≤ n ∧ n < 10 ∧ c.length ≤ Empty.sizes (n - 3) * K ∧ (f = true ↔ n = 3)
  | .c1 _, n => n = 10 | .c2 .., n => n = 11 | .c3 .., n => n = 12 | .c4 .., n => n = 13 | .c5 .., n => n = 14 | .c6 .., n => n = 15
  | .lock .., n => n = 16
theorem check_at {P : Plan} {K out r L} {γ : List (Got G)} {σ} (h : P.checkStage t out r L γ = some (.inl σ)) : At K σ (10 + γ.length) := by
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩
  all_goals simp only [Plan.checkStage] at h
  · cases h; rfl
  all_goals
    rcases e₀ : t.coinOf g₀ with _ | r₀ <;> rw [e₀] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; rfl
  · cases h; rfl
  all_goals
    rcases e₂ : t.coinOf g₂ with _ | r₂ <;> rw [e₂] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; rfl
  · cases h; rfl
  all_goals
    rcases e₄ : t.coinOf g₄ with _ | r₄ <;> rw [e₄] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · split_ifs at h; cases h; rfl
  · rcases e₅ : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v <;> rw [e₅] at h <;>
      simp only [Option.elim_none, Option.elim_some] at h <;> split_ifs at h <;> cases h
    subst_vars; rfl
theorem stage_at (b : Batch t) (hk : t.slots = 0) {σ} (st : t.plan.stage t γ = some (.inl σ)) : At t.attempts σ γ.length := by
  obtain ⟨S, key, ⟨K, k, w, T⟩, rfl⟩ := b.form
  obtain rfl : k = 0 := hk
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · cases st; rfl
  · cases st; rfl
  · cases st; rfl
  simp only [Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
  have deep : ∀ e live, Deep Short ((Task.batch S key ⟨K, 0, w, T⟩).plan.program e live) 7 := fun _ _ => deep_batching _ _ _ b.1.2.2.2.1 _
  split_ifs at st
  split at st
  · cases st
  · rename_i c cur _ e'
    cases st
    obtain ⟨a, a'⟩ := reach_wide (deep _ _) (wide_batching _ _ _ b.1.2.2.2.1 _) e'
    exact ⟨by simp, by simp; omega, a, by simp⟩
  · rename_i out seen γ' e'
    have := reach_deep (deep _ _) e'
    rw [show (g₁ :: g₂ :: g₃ :: γ).length = 10 + γ'.length by simp; omega]
    exact check_at st
theorem fly_early (b : Batch t) (hk : t.slots = 0) {γ₀ s f} (e : (t.plan.party t j).after (heardOf γ₀) = .send s f) :
    γ₀.length ≤ 16 := by
  rw [show γ₀.length = (heardOf γ₀).length from (List.length_map ..).symm]
  generalize heardOf γ₀ = γ at *
  obtain ⟨σ, st, rfl⟩ := (member_fly hk).1 ⟨f, e⟩
  have a := stage_at b hk st
  cases σ <;> simp only [At] at a <;> omega
def sumAt : Field G → Option Form | .sum _ x => some x | _ => none
def Fits (t : Task G) (j : Party G) (F : List (Field G)) (b : Message G) : Prop :=
  (F.findSome? sumAt).elim (b.sum = 0) (fun x => Van (Form.span x) b.sum) ∧
    ∀ f ∈ F, Pure.Lists f → f ≠ .nonces → if j ∈ f.senders t then Van (Form.span (f.entry t j)) (b.entry j) else b.entry j = 0
theorem van_padded (o : PartyState G) (a n m : ℕ) (x) (h : n ≤ m) : Van (Form.span [(false, m)]) (o.padded t j a n x) :=
  (van_cut (n, 0) _).mono h le_rfl
theorem fits_at (F : Facts) (ok : G.Ok) (b : Batch t) (hk : t.slots = 0) (hj : j ∈ t.parties) {γ₀ s f} (e : (t.plan.party t j).after (heardOf γ₀) = .send s f)
    (one : 1 ≤ γ₀.length) (o) :
    Fits t j (t.rounds.getD γ₀.length []) (s.body o) ∧ ((∀ f ∈ t.rounds.getD γ₀.length [], ¬ Pure.Lists f) → (s.body o).entry j = 0) := by
  have lists := F.listsFit G t j γ₀ s f ok b hj e
  rw [show γ₀.length = (heardOf γ₀).length from (List.length_map ..).symm] at one lists ⊢
  generalize heardOf γ₀ = γ at *
  obtain ⟨σ, st, rfl⟩ := (member_fly hk).1 ⟨f, e⟩
  have a := stage_at b hk st
  have listed {x} {f : Form} (n) (e : t.rounds.getD γ.length [] = [.list f]) (q : t.plan.sentAt t j n σ = listSent j t.dealers.toFinset ∅ x)
      (u : (t.plan.sentAt t j n σ).lists → ∃ X ∈ t.rounds.getD γ.length [], Pure.Lists X ∧ j ∈ X.senders t ∧
        ∀ o, cut (Form.span (X.entry t j)) (((t.plan.sentAt t j n σ).body o).entry j) = ((t.plan.sentAt t j n σ).body o).entry j) :
      Fits t j (t.rounds.getD γ.length []) ((t.plan.sentAt t j n σ).body o) := by
    rw [e] at u ⊢; refine ⟨by rw [q]; rfl, fun f' m _ _ => ?_⟩
    cases List.mem_singleton.1 m
    split_ifs with c
    · obtain ⟨X, m, -, -, w⟩ := u (by rw [q]; exact decide_eq_true (List.mem_toFinset.2 c))
      cases List.mem_singleton.1 m; exact van_of_cut (w o)
    · rw [q]; exact if_neg (mt List.mem_toFinset.1 c)
  obtain ⟨S, key, ⟨K, k, w', T⟩, rfl⟩ := b.form
  obtain rfl : k = 0 := hk
  have hj' : j ∈ (Task.batch S key ⟨K, 0, w', T⟩).partyList := mem_olds.2 hj
  cases σ with
  | first => exact absurd a (by simp only [At]; omega)
  | deal => rw [show γ.length = 1 from a]; exact ⟨⟨rfl, by simp [Task.rounds, Pure.Lists]⟩, fun _ => rfl⟩
  | squares =>
    rw [show γ.length = 2 from a]
    refine ⟨⟨van_padded o _ _ _ _ le_rfl, fun f m u _ => ?_⟩, fun _ => rfl⟩
    split_ifs; exacts [van_zero _, rfl]
  | shows r first c cur =>
    obtain ⟨a1, a2, a3, -⟩ := a
    have z : ((Plan.sentAt (Task.batch S key ⟨K, 0, w', T⟩).plan (.batch S key ⟨K, 0, w', T⟩) j (γ.length + 1) (.shows r first c cur)).body o).entry j = 0 := by
      simp only [Plan.sentAt]; split_ifs <;> rfl
    refine ⟨⟨?_, fun f m u _ => by rw [z]; split_ifs; exacts [van_zero _, rfl]⟩, fun _ => z⟩
    have len : (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1 : List (List (Affine × Affine) × Affine)).length ≤
        Empty.sizes (γ.length - 3) * K := (List.length_zipWith.trans_le (min_le_left ..)).trans a3
    generalize γ.length = n at *
    interval_cases n <;> exact van_padded o _ _ _ _ len
  | c1 => have n : γ.length = 10 := a; exact ⟨listed _ (by rw [n]; rfl) rfl lists, fun u => absurd trivial (u (.list [(false, 8), (true, 16)]) (by rw [n]; exact List.mem_singleton_self _))⟩
  | c3 => have n : γ.length = 12 := a; exact ⟨listed _ (by rw [n]; rfl) rfl lists, fun u => absurd trivial (u (.list [(false, 8)]) (by rw [n]; exact List.mem_singleton_self _))⟩
  | c5 => have n : γ.length = 14 := a; exact ⟨listed _ (by rw [n]; rfl) rfl lists, fun u => absurd trivial (u (.list [(false, 8)]) (by rw [n]; exact List.mem_singleton_self _))⟩
  | c2 =>
    rw [show γ.length = 11 from a]
    exact ⟨⟨van_padded o _ _ _ _ (by show 16 * (_ : ℕ) - 16 ≤ 16 * _ - 16; exact le_rfl), by simp [Task.rounds, checkRounds, Pure.Lists]⟩, fun _ => rfl⟩
  | c4 =>
    rw [show γ.length = 13 from a]
    exact ⟨⟨van_padded o _ _ _ _ (by show 16 * (Plan.k2 _ + 1) - 16 ≤ 16 * Plan.k2 _; omega), by simp [Task.rounds, checkRounds, Pure.Lists]⟩, fun _ => rfl⟩
  | c6 =>
    have n : γ.length = 15 := a
    obtain ⟨X, m, u, v, w⟩ := lists (decide_eq_true hj)
    rw [n] at m ⊢
    refine ⟨⟨rfl, fun f m' _ _ => ?_⟩, fun q => absurd u (q X m)⟩
    cases List.mem_singleton.1 m; cases List.mem_singleton.1 m'
    rw [if_pos v]; rw [n] at w; exact van_of_cut (w o)
  | lock =>
    rw [show γ.length = 16 from a]
    refine ⟨⟨rfl, fun f m u _ => ?_⟩, fun _ => rfl⟩
    split_ifs; exacts [van_zero _, rfl]
theorem same_head {b : Message G} {f n} (hb : Batch l.task) (h : Fitted l M) (e : (f, n) ∈ l.fields.zipIdx) (u : j ∈ f.senders l.task)
    (sm : Same l.task j b (M j)) {x : Bytes} (q : Same l.task j b [(f, atN M j n)] → (atN M j n).take 1 ⊆ [x])
    (ne : sentForm l j f ≠ []) : (atN M j n).headD [] = x := by
  have a := (h.formed (senders_old hb (List.fst_mem_of_mem_zipIdx e) u)).at e
  have := q fun y m => List.mem_singleton.1 m ▸ sm _ a
  have len := (at_fits hb h e u).length_eq
  rcases w : atN M j n with _ | ⟨y, L⟩ <;> rw [w] at this len
  · exact (ne (List.length_eq_zero_iff.1 len)).elim
  · exact List.mem_singleton.1 (this (by simp))
theorem cut_of {given} (hb : Batch l.task) (h : Fitted l M) (w : WordFits l word) :
    cutOf l (formReply l M word given) = ⟨csOf' l M word, psOf l M given l.party⟩ := by rw [cutOf, cut_formed hb h w rfl rfl]; rfl
theorem van_sum {n} {L : List (Party G)} {v : Party G → Vals} (h : ∀ j ∈ L, Van n (v j)) : Van n (L.map v).sum := by
  induction L with
  | nil => exact van_zero _
  | cons a L ih =>
    have u := h a List.mem_cons_self; have w := ih fun j m => h j (List.mem_cons_of_mem _ m)
    intro i; rw [List.map_cons, List.sum_cons]
    exact ⟨fun c => by simp [(u i).1 c, (w i).1 c], fun c => by simp [(u i).2 c, (w i).2 c]⟩
theorem early_fields (hb : Batch l.task) (tr : l.attempts = 0) (one : 1 ≤ l.n) (early : l.n < 19) : .nonces ∉ l.fields ∧
    ((∃ x F, l.fields = .sum (if l.task.slots = 0 ∨ l.n = 6 then l.task.dealers else l.task.partyList) x :: F) ∨ ∀ f ∈ l.fields, sumAt f = none) := by
  obtain ⟨S, key, ⟨K, k, w, T⟩, e⟩ := hb.form
  rw [Link.fields, if_pos tr, e]
  generalize l.n = n at one early
  rcases k with _ | k
  · interval_cases n <;> simp [Task.rounds, checkRounds, sumAt]
  · interval_cases n <;> simp [Task.rounds, sumAt]
variable {b : Party G → Message G} (hb : Batch l.task) (tr : l.attempts = 0) (one : 1 ≤ l.n) (early : l.n < 19) (h : Fitted l M) (sm : ∀ j ∈ l.task.parties, Same l.task j (b j) (M j))
  (ft : ∀ j ∈ l.task.parties, Fits l.task j l.fields (b j) ∧ ((∀ f ∈ l.fields, ¬ Pure.Lists f) → (b j).entry j = 0))
include hb tr one early h sm ft
theorem heard_sum (ps c w) : (heardAs g l ⟨csOf' l M word, ps⟩ c w).sum =
    ∑ j ∈ (if l.task.slots = 0 ∨ l.n = 6 then l.task.dealers else l.task.partyList).toFinset, (b j).sum := by
  have nd : (if l.task.slots = 0 ∨ l.n = 6 then l.task.dealers else l.task.partyList).Nodup := by
    split_ifs
    · obtain ⟨S, key, K, e'⟩ := hb.form; rw [e']; exact (sort_nodup ..).sublist (List.take_sublist ..)
    · exact sort_nodup ..
  have old {j} (m : j ∈ (if l.task.slots = 0 ∨ l.n = 6 then l.task.dealers else l.task.partyList)) : j ∈ l.task.parties := by
    split_ifs at m; exacts [mem_olds.1 (dealers_sub m), mem_olds.1 m]
  have fields := (early_fields hb tr one early).2
  generalize (if l.task.slots = 0 ∨ l.n = 6 then l.task.dealers else l.task.partyList) = D at *
  show ((⟨csOf' l M word, ps⟩ : Cut G).find sumAt).elim 0 (fun y => unpack y.1 y.2) = _
  rcases fields with ⟨x, F, e⟩ | e
  · have v (j) (m : j ∈ D) : Van (Form.span x) (b j).sum := by have := (ft j (old m)).1.1; rwa [e] at this
    have p (j) (m : j ∈ D) : unpack x ((atN M j 0).headD []) = (b j).sum := by
      rw [same_head (f := .sum D x) hb h (by rw [e]; exact List.mem_cons_self) m (sm j (old m)) (fun q => q _ (List.mem_singleton_self _))
        (by simp [sentForm, Field.senders, m]), Byte.unpack_pack, ← (v j m).cut]
    simp only [Cut.find, csOf', e, List.zipIdx_cons, List.flatMap_cons, csAt, List.map_append, List.map_cons, List.cons_append, List.findSome?_cons,
      sumAt, Option.map_some, Option.elim_some]
    rw [List.map_congr_left p, Byte.unpack_pack, ← (van_sum v).cut, List.sum_toFinset _ nd]
  · rw [Cut.find, List.findSome?_eq_none_iff.2, Option.elim_none, Finset.sum_eq_zero fun j m => ?_]
    · have := (ft j (old (List.mem_toFinset.1 m))).1.1; rwa [List.findSome?_eq_none_iff.2 e] at this
    · intro y my
      obtain ⟨z, u, rfl⟩ := List.mem_map.1 my
      obtain ⟨⟨f, n⟩, a, u⟩ := List.mem_flatMap.1 u
      have := e f (List.fst_mem_of_mem_zipIdx a)
      cases f <;> simp only [csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u <;> try cases this
      all_goals first | (subst u; rfl) | (obtain ⟨_, _, rfl⟩ := u; rfl)
theorem heard_list (ps c w) (hj : j ∈ l.task.parties) : (heardAs g l ⟨csOf' l M word, ps⟩ c w).list j = (b j).entry j := by
  rw [list_eq]
  rcases e : (⟨csOf' l M word, ps⟩ : Cut G).listed j with _ | ⟨f, y⟩
  · by_cases c : ∃ f ∈ l.fields, Pure.Lists f
    · obtain ⟨f, m, u⟩ := c
      have := (ft j hj).1.2 f m u fun q => (early_fields hb tr one early).1 (q ▸ m)
      rw [if_neg fun v => by obtain ⟨_, q⟩ := listed_some (m := M) (word := word) (ps := ps) m u v; rw [e] at q; cases q] at this
      exact this.symm
    · exact ((ft j hj).2 fun f m u => c ⟨f, m, u⟩).symm
  · obtain ⟨n, a, u, v, rfl⟩ := listed_spec e
    have m := List.fst_mem_of_mem_zipIdx a
    have ne : f ≠ .nonces := fun q => (early_fields hb tr one early).1 (q ▸ m)
    have := (ft j hj).1.2 f m u ne; rw [if_pos v] at this
    rw [Option.elim_some, same_head (x := pack (f.entry l.task j) ((b j).entry j)) hb h a v (sm j hj) ?_ ?_, Byte.unpack_pack, ← this.cut]
    · cases f <;> first | exact u.elim | exact (ne rfl).elim | exact fun q' => q' _ (List.mem_singleton_self _)
    · cases f <;> first | exact u.elim | exact (ne rfl).elim | (unfold sentForm; dsimp only; rw [if_neg (not_not.2 v)]; exact List.cons_ne_nil _ _)
omit tr one early ft
theorem told_eq {s x n} (e : (Field.toCoordinator s x, n) ∈ l.fields.zipIdx) (u : j ∈ s) (F : ∀ f ∈ l.fields.take n, ¬ (f matches .toCoordinator .. | .batched ..)) :
    (M j).toCoordinator = cut (Form.span x) (b j).toCoordinator := by
  have hj := senders_old hb (List.fst_mem_of_mem_zipIdx e) u
  have p := same_head (x := pack x (b j).toCoordinator) hb h e u (sm j hj) (fun q => q _ (List.mem_singleton_self _)) (by simp [sentForm, Field.senders, u])
  have f1 := (h.formed hj).1
  have e' := List.mk_mem_zipIdx_iff_getElem?.1 e
  rw [← f1] at e' F
  rw [← Byte.unpack_pack, ← p, atN, Parts.toCoordinator, Parts.values]
  clear p f1 e
  generalize M j = P at *
  induction P generalizing n with
  | nil => cases e'
  | cons y P ih =>
    cases n with
    | zero => obtain ⟨f, z⟩ := y; cases e'; rfl
    | succ n =>
      have := F y.1 (by simp)
      obtain ⟨f, z⟩ := y
      rw [List.getElem?_cons_succ, ← ih (fun f m => F f (List.mem_cons_of_mem _ m)) e']
      cases f <;> first | rfl | simp at this
end MoulinHelped.ByteBlame.Road.Empty
