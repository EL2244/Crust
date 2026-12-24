import MoulinHelped.Adaptive.OnBytes.Witness.HandWalk
import MoulinHelped.Adaptive.OnBytes.Witness.Spec
import Common.Threshold.Proof.Simulate
/-! # The keys that a first reply makes belong to the party's host -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type}

theorem leaves_right {Q Z Z₀ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {P : β → Prop} :
    ∀ {p : Prog (Q ⊕ Z) (Two R V) β}, Leaves P p → Leaves P (right (V₀ := V₀) p)
  | .ret _, h => h
  | .draw .., h => fun b => leaves_right (h b)
  | .ask (.inl _) _, h => fun b => leaves_right (h b)
  | .ask (.inr _) _, h => fun b => leaves_right (h b)
theorem leaves_fst {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    ∀ {p : Prog Q R β} (s), Leaves P p → Leaves (fun r => P r.1) (p.serve h s)
  | .ret _, _, u => u
  | .draw .., s, u => fun b => leaves_fst h s (u b)
  | .ask x _, s, u => Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) (h x s)) fun r _ => leaves_fst h r.2 (u r.1)
variable {k : Kit G}
theorem leaves_sec (x : SecretCall G) (u : x.kept = false) (m : (Mid G).σ × (Lows k).σ) {P : x.Reply → Safe G → Prop}
    (h : Leaves (fun r => P r.1 r.2) (m.2.1.answer k true x)) : Leaves (fun r => P r.1 r.2.2.1) (handler k (.sec x u) m) := by
  show Leaves _ ((fun r => (r.1.1, r.1.2, r.2)) <$> (right ((Lows k).host x m.2) >>= fun r => Prog.ret ((r.1, ((), m.1.2)), r.2)))
  have a : Leaves (fun r : x.Reply × Safe G × Ring G => P r.1 r.2.1) ((Lows k).host x m.2) :=
    Leaves.map _ (leaves_fst (P := fun r : x.Reply × Safe G => P r.1 r.2) _ _ h)
  exact Leaves.map _ (Leaves.bind (leaves_right a) fun _ h => h)
/-- From a safe that meets P, each result of p meets Q. -/
def Hoare (k : Kit G) (P : Safe G → Prop) (p : W G β) (Q : β → Safe G → Prop) : Prop :=
  ∀ w (m : (Mid G).σ × (Lows k).σ), P m.2.1 → Leaves (fun r => ∀ b ∈ r.1.1, Q b r.2.2.1) ((p w).serve (handler k) m)
theorem Hoare.bind {P Q Q'} {p : W G β} {f : β → W G γ} (h : Hoare k P p Q) (h' : ∀ b, Hoare k (Q b) (f b) Q') : Hoare k P (p >>= f) Q' := fun w m u => by
  show Leaves _ (Prog.serve _ (p w >>= _) m)
  rw [serve_bind_]
  refine Leaves.bind (h w m u) ?_
  rintro ⟨⟨_ | b, w₁⟩, m₁⟩ v
  · exact fun _ c => nomatch c
  · exact h' b w₁ m₁ (v b rfl)
theorem Hoare.pure {P : Safe G → Prop} {Q} {b : β} (h : ∀ s, P s → Q b s) : Hoare k P (pure b) Q := fun _ _ u _ c => by cases c; exact h _ u
theorem Hoare.need {P : Safe G → Prop} (c : Prop) : Hoare k P (need' c) fun _ => P := by
  unfold need'; split_ifs
  exacts [.pure fun _ => id, fun _ _ _ _ c => nomatch c]
theorem Hoare.sec {P : Safe G → Prop} (x : SecretCall G) (u : x.kept = false) {Q : x.Reply → Safe G → Prop}
    (h : ∀ s, P s → Leaves (fun r => Q r.1 r.2) (s.answer k true x)) : Hoare k P (down (.sec x u)) Q := fun _ m v =>
  Leaves.bind (leaves_sec x u m (h _ v)) fun _ q _ c => by cases c; exact q
theorem Hoare.mapM {f : δ → W G β} (J : List (δ × β) → Safe G → Prop) (h : ∀ done a, Hoare k (J done) (f a) fun b => J (done ++ [(a, b)])) :
    ∀ (l : List δ) done, Hoare k (J done) (l.mapM f) fun r s => ∃ d, d.map (·.1) = l ∧ d.map (·.2) = r ∧ J (done ++ d) s
  | [], done => .pure fun s u => ⟨[], rfl, rfl, by simpa using u⟩
  | a :: l, done => by
    rw [List.mapM_cons]
    refine (h done a).bind fun b => (Hoare.mapM J h l _).bind fun r => .pure ?_
    rintro s ⟨d, rfl, rfl, u⟩
    exact ⟨(a, b) :: d, rfl, rfl, by simpa using u⟩
theorem shown_of {l : List Bytes} {o : List (Option (Party G))} {h n} (e : o.length = l.length) (u : o[n]? = some (some h)) : ShownAt l o h n := by
  have lt : n < l.length := e ▸ (List.getElem?_eq_some_iff.1 u).1
  refine ⟨l[n], List.getElem?_eq_getElem lt, List.mem_filterMap.2 ⟨(l[n], some h), List.mem_of_getElem? (i := n) ?_, if_pos rfl⟩⟩
  rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem lt, u⟩
theorem get_more {l l' : List β} {n : ℕ} {a} (u : l[n]? = some a) : (l ++ l')[n]? = some a := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]
theorem lookup_mem {d : List (δ × Party G × ℕ)} {j} (u : j ∈ d.map (·.2.1)) : ∃ y ∈ d, (d.map (·.2)).lookup j = some y.2.2 ∧ y.2.1 = j := by
  induction d with
  | nil => cases u
  | cons y d ih =>
    by_cases e : j = y.2.1
    · exact ⟨y, List.mem_cons_self, by rw [List.map_cons, List.lookup_cons, show (j == y.2.1) = true by simpa using e], e.symm⟩
    · obtain ⟨z, m, a, b⟩ := ih ((List.mem_cons.1 u).resolve_left e)
      exact ⟨z, List.mem_cons_of_mem _ m, by rw [List.map_cons, List.lookup_cons, show (j == y.2.1) = false by simpa using e]; exact a, b⟩
theorem Hoare.map {P Q} {p : W G β} (f : β → γ) (h : Hoare k P p fun b => Q (f b)) : Hoare k P (f <$> p) Q := h.bind fun _ => .pure fun _ => id
theorem Hoare.weaken {P P' : Safe G → Prop} {Q} {p : W G β} (h : Hoare k P p Q) (u : ∀ s, P' s → P s) : Hoare k P' p Q := fun w m v => h w m (u _ v)
theorem pair_owned (h ct n a b) {P : Safe G → Prop} {Q : ℕ → Safe G → Prop}
    (u : ∀ s y, P s → Q s.pairs.length { s with pairs := s.pairs ++ [y], pairsOf := s.pairsOf ++ [some h] }) : Hoare k P (down (.sec (.pair h ct n a b))) Q :=
  .sec _ _ fun _ v => Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => u _ _ v
theorem run_owned (n a) {P : Safe G → Prop} {Q : ℕ → Safe G → Prop}
    (u : ∀ s y, P s → Q s.names.length { s with names := s.names ++ [y], namesOf := s.namesOf ++ [s.pairsOf.getD n none] }) :
    Hoare k P (down (.sec (.run n a))) Q := .sec _ _ fun _ v _ => u _ _ v
theorem keysOwned : KeysOwned := fun G k l x w w' m u => by
  let h := k.host l.party; let O := m.2.1.pairsOf
  let I (s : Safe G) := Listed s ∧ O <+: s.pairsOf
  let J (d : List (((Field G × Party G) × Bytes) × Party G × ℕ)) (s : Safe G) := I s ∧ ∀ z ∈ d, z.2.1 = z.1.1.2 ∧ s.pairsOf[z.2.2]? = some (some h)
  refine (?_ : Hoare k I (l.keyed k x w) fun l' s => (∀ y ∈ x.ps, ShownAt s.pairs s.pairsOf h (l'.keys y.1.2)) ∧ ∀ j ∈ l.task.partners l.party,
    j ∈ x.ps.map (·.1.2) ∨ O[l.keys j]? = some (some h) → ShownAt s.names s.namesOf h (l'.runs j)) w' m ⟨u, List.prefix_rfl⟩
  unfold Link.keyed
  dsimp only
  split_ifs
  case' neg => refine Hoare.bind (Q := fun _ => I) (.sec _ _ fun s v _ => v) fun y => ?_
  case' pos => refine Hoare.bind (Q := fun _ => I) (.pure fun s v => v) fun y => ?_
  all_goals
    refine (Hoare.need _).bind fun _ => ((Hoare.mapM J (fun done a => (Hoare.need _).bind fun _ => .map _ (pair_owned _ _ _ _ _ ?_)) x.ps []).weaken
      fun s v => ⟨v, fun _ c => nomatch c⟩).bind fun got => ?_
    · rintro s b ⟨⟨⟨l1, l2⟩, p⟩, q⟩
      refine ⟨⟨⟨by simp [l1], l2⟩, p.trans (List.prefix_append ..)⟩, fun z mz => (List.mem_append.1 mz).elim (fun c => ⟨(q z c).1, get_more (q z c).2⟩) fun c => ?_⟩
      cases List.mem_singleton.1 c
      exact ⟨rfl, by simp [← l1, h]⟩
    let keys (j : Party G) := (got.lookup j).getD (l.keys j)
    let K (s : Safe G) := s.pairsOf.length = s.pairs.length ∧ ∀ j, j ∈ x.ps.map (·.1.2) ∨ O[l.keys j]? = some (some h) → s.pairsOf[keys j]? = some (some h)
    refine ((Hoare.mapM (fun (d : List (Party G × Party G × ℕ)) s => K s ∧ s.namesOf.length = s.names.length ∧ ∀ z ∈ d, z.2.1 = z.1 ∧
      s.namesOf[z.2.2]? = some (s.pairsOf.getD (keys z.1) none)) (fun done a => .map _ (run_owned _ _ ?_)) _ []).weaken ?_).bind fun runs => .pure ?_
    · rintro s b ⟨p, l2, q⟩
      refine ⟨p, by simp [l2], fun z mz => (List.mem_append.1 mz).elim (fun c => ⟨(q z c).1, get_more (q z c).2⟩) fun c => ?_⟩
      cases List.mem_singleton.1 c
      exact ⟨rfl, by simp [← l2, keys]⟩
    · rintro s ⟨d, e, rfl, ⟨⟨l1, l2⟩, p⟩, q⟩
      refine ⟨⟨l1, fun j c => ?_⟩, l2, fun _ c => nomatch c⟩
      by_cases g : j ∈ d.map (·.2.1)
      · obtain ⟨z, mz, a, -⟩ := lookup_mem g
        simp only [keys, a]; exact (q z mz).2
      · have n : (d.map (·.2)).lookup j = none := List.lookup_eq_none_iff.2 fun z mz => by
          obtain ⟨y, my, rfl⟩ := List.mem_map.1 mz
          simpa using fun c : j = y.2.1 => g (c ▸ List.mem_map.2 ⟨y, my, rfl⟩)
        simp only [keys, n, Option.getD_none]
        refine c.elim (fun c => (g ?_).elim) fun c => by obtain ⟨t, e⟩ := p; rw [← e]; exact get_more c
        rw [← e, List.map_map] at c
        obtain ⟨y, my, rfl⟩ := List.mem_map.1 c
        exact List.mem_map.2 ⟨y, my, (q y my).1⟩
    · rintro s ⟨d, e, rfl, ⟨l1, p⟩, l2, q⟩
      refine ⟨fun y my => shown_of l1 (p _ (.inl (List.mem_map.2 ⟨y, my, rfl⟩))), fun j mj c => shown_of l2 ?_⟩
      rw [← e] at mj
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 mj
      obtain ⟨z, mz, a, b⟩ := lookup_mem (j := y.1) (List.mem_map.2 ⟨y, my, (q y my).1⟩)
      have := (q z mz).2
      rw [← (q z mz).1, b, List.getD_eq_getElem?_getD, p _ c] at this
      simpa only [a, Option.getD_some] using this
end MoulinHelped.Adaptive.OnBytes.Witness
