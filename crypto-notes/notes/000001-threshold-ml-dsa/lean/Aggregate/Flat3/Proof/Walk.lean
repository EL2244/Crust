import Aggregate.Flat3.Proof.Run
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Reader.Caps
import Aggregate.Outer.Proof.Reader.SoundWalk
open Aggregate.Iop.Compile

/-! # The rounds of a run at category 3, the listing's reading of them, and the count of calls -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_at NoSend single_tail treeCost Rising)
variable [F : Frame]

abbrev Str : Type := Fin 208 → Word
abbrev Item : Type := Fin 8192 → Word

/-- The rounds of a chain, each with the stream of its value in D. -/
def told (D : Log) : Chain Srt → List (Words Nw × Str)
  | .first c m => [(m, stream ((D (Chain.first c m).last).getD 0))]
  | .next ch i k m => told D ch ++ [(m, stream ((D (Chain.next ch i k m).last).getD 0))]
def hist (D : Log) (l : Link) : List (Words Nw × Str) := l.past.elim [] (told D)

/-- The rounds are linked, with numbers of rounds read modulo 2^16. -/
def Chained (D : Log) : Chain Srt → Prop
  | .first _ _ => True
  | .next ch i k _ => Chained D ch ∧ i = ch.num + 1 ∧ ∃ u, D ch.last = some u ∧ cv u = k
def Inv (D : Log) (l : Link) : Prop := ∀ ch ∈ l.past, Chained D ch ∧ ch.cls = l.cls ∧ D ch.last = some l.val

/-- From l to l', n rounds end, and the class and Inv are kept. -/
def Grows (D : Log) (l l' : Link) (n : ℕ) : Prop :=
  l'.cls = l.cls ∧ (Inv D l → Inv D l') ∧ (hist D l').length = (hist D l).length + n

variable {D : Log}

theorem Grows.refl (l : Link) : Grows D l l 0 := ⟨rfl, id, rfl⟩
theorem Grows.trans {a b c : Link} {m n : ℕ} (h : Grows D a b m) (h' : Grows D b c n) : Grows D a c (m + n) :=
  ⟨h'.1.trans h.1, h'.2.1 ∘ h.2.1, by rw [h'.2.2, h.2.2, Nat.add_assoc]⟩
theorem grows_msg (l : Link) (w : List Word) : Grows D l { l with msg := w } 0 := ⟨rfl, id, rfl⟩

theorem hist_closed {l : Link} {u : Val} (h : D l.next.last = some u) :
    hist D (l.closed u) = hist D l ++ [(cut l.msg, stream u)] := by
  obtain ⟨c, _ | ch, v, m⟩ := l
  · show [(_, stream ((D _).getD 0))] = _
    erw [h]; rfl
  · show _ ++ [(_, stream ((D _).getD 0))] = _
    erw [h]; rfl

theorem grows_closed {l : Link} {u : Val} (h : D l.next.last = some u) : Grows D l (l.closed u) 1 := by
  refine ⟨rfl, fun hi ch e => ?_, by rw [hist_closed h]; simp⟩
  obtain rfl : l.next = ch := Option.some.inj e
  refine ⟨?_, ?_, h⟩
  all_goals obtain ⟨c, _ | ch, v, m⟩ := l
  · trivial
  · exact ⟨(hi ch rfl).1, rfl, v, (hi ch rfl).2.2, rfl⟩
  · rfl
  · exact (hi ch rfl).2.1

/-! ## The check on the rounds to come -/

def items (m : Words Nw) : ℕ → Item := fun _ j => m.at j
def parsed (tr : List (Words Nw × Str)) : List ((ℕ → Item) × Str) := tr.map fun a => (items a.1, a.2)
abbrev Q : Type 1 := FlatQ Item Str F.Row Unit

/-- The run ends with the link L. The rounds new lie between l and L, the first message to come starts with the words
that l has absorbed, q accepts these rounds on the rows ws, and it reads no place outside P. -/
def Ok (D : Log) (L : Link) (ws : ℕ → ℕ → F.Row) (P : Set (ℕ × ℕ)) (q : Q) (l : Link) : Prop :=
  ∃ new, hist D L = hist D l ++ new ∧
    (∀ j < l.msg.length, j < Nw → ((new.map Prod.fst).headD (cut L.msg)).at j = l.msg.getD j 0) ∧
    q.Accepts ws (parsed new) (items (cut L.msg)) ∧ q.places ws (parsed new) (items (cut L.msg)) ⊆ P

variable {L l : Link} {ws : ℕ → ℕ → F.Row} {P : Set (ℕ × ℕ)}

theorem ok_done : Ok D L ws P (.done (some ())) L :=
  ⟨[], by simp, fun _ _ h => cut_at _ h, rfl, Set.empty_subset _⟩

theorem ok_chal {C : Type} {μ : PMF C} {take : Str → C} {k : C → Q} {w : List Word} {u : Val}
    (h : D ({ l with msg := l.msg ++ w } : Link).next.last = some u)
    (hk : Ok D L ws P (k (take (stream u))) (({ l with msg := l.msg ++ w } : Link).closed u)) :
    Ok D L ws P (.chal C μ take k) l := by
  obtain ⟨new, h1, -, h3, h4⟩ := hk
  rw [hist_closed h, List.append_assoc] at h1
  refine ⟨_, h1, fun j hj hN => ?_, h3, Set.union_subset (Set.empty_subset _) h4⟩
  show (cut (l.msg ++ w)).at j = _
  rw [cut_at _ hN, List.getD_append _ _ _ _ hj]

theorem ok_msg {M : Type} {d : Decode M} (hd : d.w ≤ 8192) {w : List Word} (hw : w.length = d.w) (hl : l.msg = [])
    {q q' : Q} (hq : ∀ m : Words Nw, d.pad 8192 hd (items m 0) = d.run (fun i => w.getD i 0) →
      (∀ y, q.step ws y (items m) = q'.step ws y (items m)) ∧ q.ends ws (items m) = q'.ends ws (items m) ∧
        q.reads ws (items m) = q'.reads ws (items m))
    (hk : Ok D L ws P q' { l with msg := l.msg ++ w }) : Ok D L ws P q l := by
  obtain ⟨new, h1, h2, h3, h4⟩ := hk
  have e := hq ((new.map Prod.fst).headD (cut L.msg)) (congrArg d.run (funext fun i => by
    have := h2 i (by simp [hl, hw]) (by have := i.2; unfold Nw; omega)
    simpa [hl, items] using this))
  refine ⟨new, h1, by simp [hl], ?_⟩
  rcases new with _ | ⟨a, new⟩
  · exact ⟨by unfold FlatQ.Accepts; erw [e.2.1]; exact h3, by erw [FlatQ.places, e.2.2]; exact h4⟩
  · refine ⟨?_, ?_⟩
    · show ((FlatQ.walk ws (parsed new) (q.step ws a.2 (items a.1))).ends ws _).isSome
      erw [e.1]; exact h3
    · show q.reads ws (items a.1) ∪ FlatQ.places ws (parsed new) _ (q.step ws a.2 (items a.1)) ⊆ P
      erw [e.1, e.2.2]; exact h4

theorem ok_send {M : Type} {d : Decode M} (hd : d.w ≤ 8192) {w : List Word} (hw : w.length = d.w) (hl : l.msg = [])
    {k : M → Q} (hk : Ok D L ws P (k (d.run fun i => w.getD i 0)) { l with msg := l.msg ++ w }) :
    Ok D L ws P (.send M (d.pad 8192 hd) k) l :=
  ok_msg hd hw hl (fun m e => by rw [← e]; exact ⟨fun _ => rfl, rfl, rfl⟩) hk

theorem ok_commit {i : ℕ} {M : Type} {d : Decode M} (hd : d.w ≤ 8192) {w : List Word} (hw : w.length = d.w)
    (hl : l.msg = []) {k : M → Q} (hk : Ok D L ws P (k (d.run fun i => w.getD i 0)) { l with msg := l.msg ++ w }) :
    Ok D L ws P (.commit i M (d.pad 8192 hd) k) l :=
  ok_msg hd hw hl (fun m e => by rw [← e]; exact ⟨fun _ => rfl, rfl, rfl⟩) hk

theorem ok_read {i n : ℕ} {xs : Fin n → ℕ} {k : (Fin n → F.Row) → Q} (hP : ∀ h, (i, xs h) ∈ P)
    (hk : Ok D L ws P (k fun h => ws i (xs h)) l) : Ok D L ws P (.read i n xs k) l := by
  obtain ⟨new, h1, h2, h3, h4⟩ := hk
  have hr : (Set.range fun h => (i, xs h)) ⊆ P := by rintro _ ⟨h, rfl⟩; exact hP h
  refine ⟨new, h1, h2, ?_⟩
  rcases new with _ | ⟨a, new⟩
  · exact ⟨h3, Set.union_subset hr h4⟩
  · exact ⟨h3, Set.union_subset (Set.union_subset hr (Set.union_subset_iff.1 h4).1) (Set.union_subset_iff.1 h4).2⟩

theorem told_ne : ∀ ch : Chain Srt, 1 ≤ (told D ch).length
  | .first _ _ => le_rfl
  | .next _ _ _ _ => by simp [told]

theorem told_head : ∀ ch : Chain Srt, ∃ y, (told D ch)[0]? = some (ch.start.msg, y)
  | .first _ _ => ⟨_, rfl⟩
  | .next ch _ _ _ => by
    obtain ⟨y, h⟩ := told_head ch
    exact ⟨y, by rw [told, List.getElem?_append_left (told_ne ch), h]; rfl⟩

theorem linked_of (G : Game Srt) (hG : G.cv = cv) : ∀ ch : Chain Srt, Chained D ch → (told D ch).length ≤ 2 ^ 16 →
    G.Linked D ch ∧ ch.num.val + 1 = (told D ch).length
  | .first _ _, _, _ => ⟨trivial, rfl⟩
  | .next ch i k m, ⟨h1, h2, h3⟩, h => by
    simp only [told, List.length_append, List.length_singleton] at h ⊢
    obtain ⟨a1, a2⟩ := linked_of G hG ch h1 (by omega)
    have e : i.val = ch.num.val + 1 := by
      rw [h2, Fin.val_add]
      exact Nat.mod_eq_of_lt (by show ch.num.val + 1 < 2 ^ 16; omega)
    exact ⟨⟨a1, e, hG ▸ h3⟩, by rw [← a2, ← e]; rfl⟩

theorem past_told (G : Game Srt) (hG : G.stream = stream) : ∀ (ch : Chain Srt) (u : Val), Chained D ch →
    D ch.last = some u → ((G.past D ch).map fun a => (a.1.msg, a.2)) ++ [(ch.msg, G.stream u)] = told D ch
  | .first _ _, u, _, h => by rw [told, h, hG]; rfl
  | .next ch i k m, u, ⟨h1, _, v, h3, _⟩, h => by
    rw [told, h, ← past_told G hG ch v h1 h3, Game.past, h3, hG, List.map_append]
    rfl

theorem cell_of (G : Game Srt) (hG : G.cv = cv) : ∀ (ch : Chain Srt) (r : ℕ) (a : Words Nw × Str), Chained D ch → (told D ch).length ≤ 2 ^ 16 →
    (told D ch)[r]? = some a → ∃ k, Cell.round ch.cls (Fin.ofNat _ r) k a.1 ∈ ch.cells
  | .first c m, r, a, _, _, h => by
    rcases r with _ | r
    · obtain rfl := Option.some.inj h
      exact ⟨_, List.mem_singleton_self _⟩
    · simp [told] at h
  | .next ch i k m, r, a, h1, hl, h => by
    have e := (linked_of G hG _ h1 hl).2
    simp only [told, List.length_append, List.length_singleton] at hl e
    rw [told] at h
    by_cases hr : r < (told D ch).length
    · rw [List.getElem?_append_left hr] at h
      obtain ⟨k', hk⟩ := cell_of G hG ch r a h1.1 (by omega) h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
      split at h
      · obtain rfl := Option.some.inj h
        have : i = Fin.ofNat _ r := Fin.ext (by
          have : (Chain.next ch i k m : Chain Srt).num.val = i.val := rfl
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        exact ⟨k, this ▸ List.mem_cons_self⟩
      · cases h

/-! ## Calls -/

/-- On each branch the program makes k calls at most, and its output meets P. -/
def Costs {O : Type} (P : O → Prop) : Calls O → ℕ → Prop
  | .ret o, _ => P o
  | .draw _ n, k => ∀ b, Costs P (n b) k
  | .ask _ n, k => 1 ≤ k ∧ ∀ v, Costs P (n v) (k - 1)
theorem Costs.mono {O : Type} {P Q : O → Prop} :
    ∀ {p : Calls O} {k k' : ℕ}, Costs P p k → k ≤ k' → (∀ x, P x → Q x) → Costs Q p k'
  | .ret _, _, _, h, _, hq => hq _ h
  | .draw _ _, _, _, h, hk, hq => fun b => (h b).mono hk hq
  | .ask _ _, _, _, h, hk, hq => ⟨h.1.trans hk, fun v => (h.2 v).mono (Nat.sub_le_sub_right hk _) hq⟩
theorem Costs.bind {O O' : Type} {P : O → Prop} {Q : O' → Prop} {f : O → Calls O'} {k' : ℕ}
    (hf : ∀ x, P x → Costs Q (f x) k') : ∀ {p : Calls O} {k : ℕ}, Costs P p k → Costs Q (p.bind f) (k + k')
  | .ret _, _, h => (hf _ h).mono (Nat.le_add_left _ _) fun _ x => x
  | .draw _ _, _, h => fun b => Costs.bind hf (h b)
  | .ask _ _, _, h => ⟨h.1.trans (Nat.le_add_right _ _), fun v => by
      rw [Nat.sub_add_comm h.1]
      exact Costs.bind hf (h.2 v)⟩
theorem Costs.calls {O : Type} {P : O → Prop} : ∀ {p : Calls O} {k : ℕ}, Costs P p k → p.Calls (fun _ => true) k
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun b => by first | exact (h b).calls | exact fun _ => (h b).calls
  | .ask _ _, _, h => ⟨h.1, fun v => (h.2 v).calls⟩

/-- From each state, the step makes k calls at most, and a value that it gives meets P. -/
def Spends {A : Type} (a : Act A) (k : ℕ) (P : A → Prop := fun _ => True) : Prop :=
  ∀ t, Costs (fun r => ∀ x ∈ r, P x.1) (a t) k

section
variable {A B : Type} {k k' : ℕ} {P : A → Prop} {Q : B → Prop}

theorem Spends.mono {a : Act A} {P' : A → Prop} (h : Spends a k P) (hk : k ≤ k') (hp : ∀ x, P x → P' x) :
    Spends a k' P' := fun t => (h t).mono hk fun _ hr x hx => hp _ (hr x hx)

theorem Spends.bind {a : Act A} {f : A → Act B} (ha : Spends a k P) (hf : ∀ x, P x → Spends (f x) k' Q) :
    Spends (a >>= f) (k + k') Q := fun t => Costs.bind (fun r hr => match r, hr with
      | none, _ => fun _ h => nomatch h
      | some x, hr => hf x.1 (hr x rfl) x.2) (ha t)

/-- The same behind a step with no call. -/
theorem Spends.bind0 {a : Act A} {f : A → Act B} (ha : Spends a 0 P) (hf : ∀ x, P x → Spends (f x) k Q) :
    Spends (a >>= f) k Q := (ha.bind hf).mono (Nat.zero_add _).le fun _ x => x

theorem spends_pure {x : A} (h : P x) : Spends (pure x) k P := fun _ _ e => by cases e; exact h
theorem spends_refuse : Spends (refuse : Act A) k P := fun _ _ e => nomatch e
theorem spends_need (p : Prop) : Spends (need p) k := by
  unfold need
  split
  · exact spends_pure trivial
  · exact spends_refuse
theorem spends_hint (n : ℕ) : Spends (hint n) 0 := fun _ _ _ => trivial
theorem spends_absorb (w : List Word) : Spends (absorb w) 0 := fun _ _ _ => trivial
theorem spends_recv (n : ℕ) : Spends (recv n) 0 :=
  (spends_hint _).bind0 fun _ _ => (spends_absorb _).bind0 fun _ _ => spends_pure trivial
theorem spends_draws {C : Type} (g : ℕ) (d : Decode C) : Spends (draws g d) 1 :=
  (spends_recv _).bind0 fun _ _ t => by
    by_cases h : d.w ≤ 208
    · simp only [dif_pos h]
      exact ⟨le_rfl, fun _ _ _ => trivial⟩
    · simp only [dif_neg h]
      exact fun _ _ => trivial

theorem spends_loop {f : A → Act (ℕ × B)} {key : A → ℕ} {c : ℕ} (h : ∀ x, Spends (f x) c fun y => y.1 = key x) :
    ∀ (l : List A) (acc : List (ℕ × B)), Spends (List.mapM.loop f l acc) (c * l.length)
      fun ys => ys.map Prod.fst = acc.reverse.map Prod.fst ++ l.map key
  | [], _ => spends_pure (by simp)
  | a :: l, acc => ((h a).bind fun y hy => (spends_loop h l (y :: acc)).mono le_rfl fun ys e => by
      rw [e]; simp [hy]).mono (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]) fun _ x => x

theorem spends_mapM {f : A → Act (ℕ × B)} {key : A → ℕ} {c : ℕ} (h : ∀ x, Spends (f x) c fun y => y.1 = key x)
    (l : List A) : Spends (l.mapM f) (c * l.length) fun ys => ys.map Prod.fst = l.map key :=
  spends_loop h l []

/-- The step makes no call. -/
def Quiet (a : Act A) : Prop := ∀ t, ∃ o, a t = .ret o

theorem Quiet.bind {a : Act A} {f : A → Act B} (ha : Quiet a) (hf : ∀ x, Quiet (f x)) : Quiet (a >>= f) := fun t => by
  obtain ⟨o, e⟩ := ha t
  show ∃ o, (a t).bind _ = _
  rw [e]
  cases o
  · exact ⟨none, rfl⟩
  · exact hf _ _

theorem quiet_pure (x : A) : Quiet (pure x : Act A) := fun _ => ⟨_, rfl⟩
theorem quiet_beside (a : ℕ × Dig) : Quiet (beside a) := Quiet.bind (fun _ => ⟨_, rfl⟩) fun _ => quiet_pure _

theorem quiet_paired : ∀ l, Quiet (paired l)
  | [] => quiet_pure _
  | [a] => (quiet_beside a).bind fun _ => quiet_pure _
  | a :: c :: l => by
    rw [paired]
    split
    · exact (quiet_paired l).bind fun _ => quiet_pure _
    · exact (quiet_beside a).bind fun _ => (quiet_paired (c :: l)).bind fun _ => quiet_pure _

theorem Quiet.spends {a : Act A} (ha : Quiet a) (h : ∀ t x t', Yields (fun _ => none) a t x t' → P x) :
    Spends a 0 P := fun t => by
  obtain ⟨o, e⟩ := ha t
  rw [e]
  rintro x rfl
  refine h t x.1 x.2 ?_
  rw [Yields, e]
  rfl

end

theorem spends_paired {t depth h : ℕ} (hh : h < depth) {known : List (ℕ × Dig)}
    (r : Rising t depth h (known.map Prod.fst)) :
    Spends (paired known) 0 fun out => Rising t depth (h + 1) (out.map Prod.fst) :=
  (quiet_paired known).spends fun _ out _ hy => by
    obtain ⟨-, -, -, p1, -, p3⟩ := yields_paired known r.1 hy
    refine ⟨p1, fun i hi => ?_, le_trans ?_ r.2.2⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
      obtain ⟨y, hy, e⟩ := p3 z hz
      have := r.2.1 y.1 (List.mem_map_of_mem hy)
      rw [show depth - h = depth - (h + 1) + 1 by omega, pow_succ] at this
      omega
    · rw [show (known.map Prod.fst).length = (known.map fun y => y.1 / 2).length by simp]
      refine (List.Nodup.subperm (p1.imp Nat.ne_of_lt) fun i hi => ?_).length_le
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
      obtain ⟨y, hy, e⟩ := p3 z hz
      exact List.mem_map.2 ⟨y, hy, e.symm⟩

theorem spends_hashNode (tree : Compile.Tree) (h : ℕ) (x : ℕ × Dig × Dig) :
    Spends (hashNode tree h x) 1 fun y => y.1 = x.1 := fun _ => ⟨le_rfl, fun _ _ e => by cases e; rfl⟩

theorem spends_hashLeaf (tree : Compile.Tree) (x : ℕ × List Word) :
    Spends (hashLeaf tree x) 1 fun y => y.1 = x.1 := fun _ => ⟨le_rfl, fun _ _ e => by cases e; rfl⟩

theorem spends_heights {t depth : ℕ} (tree : Compile.Tree) : ∀ (n h : ℕ) (known : List (ℕ × Dig)), h + n = depth →
    Rising t depth h (known.map Prod.fst) → Spends ((List.range' (h + 1) n).foldlM
      (fun known h => paired known >>= fun out => out.mapM (hashNode tree h)) known) (1 * treeCost t depth (h + 1) n)
  | 0, _, _, _, _ => spends_pure trivial
  | n + 1, h, known, e, r => by
    rw [treeCost, Nat.mul_add]
    refine Spends.bind (P := fun ks => Rising t depth (h + 1) (ks.map Prod.fst)) ?_ fun ks hk =>
      spends_heights tree n (h + 1) ks (by omega) hk
    refine (spends_paired (by omega) r).bind0 fun out ho => ?_
    refine (spends_mapM (spends_hashNode tree _) out).mono
      (Nat.mul_le_mul_left _ (by simpa using ho.le)) fun ks e => e ▸ ho

theorem spends_climb {t depth : ℕ} (tree : Compile.Tree) {rows : List (ℕ × List Word)} (root : Dig)
    (r : Rising t depth 0 (rows.map Prod.fst)) :
    Spends (climb tree depth rows root) (1 * treeCost t depth 0 (depth + 1)) := by
  rw [treeCost, Nat.mul_add]
  refine Spends.bind (P := fun ks => Rising t depth 0 (ks.map Prod.fst)) ?_ fun ks hk =>
    (spends_heights tree depth 0 ks (Nat.zero_add _) hk).bind (k' := 0) fun _ _ => spends_need _
  exact (spends_mapM (spends_hashLeaf tree) rows).mono
    (Nat.mul_le_mul_left _ (by simpa using r.le)) fun ks e => e ▸ r

end Aggregate.Flat3
