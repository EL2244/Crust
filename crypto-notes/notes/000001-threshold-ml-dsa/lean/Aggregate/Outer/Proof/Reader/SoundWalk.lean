import Aggregate.Outer.Proof.Reader.Run
import Aggregate.Outer.Proof.WordReading.Top

namespace Aggregate.Reader
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields (K E2 E4)

abbrev Str : Type := Fin 102 → Word
abbrev Item : Type := Fin 1280 → Word
def stream (u : Val) : Str := fun j => u (Fin.natAdd 8 j)

def told (D : Log) : Chain Srt → List (Words Nw × Str)
  | .first c m => [(m, stream ((D (Chain.first c m).last).getD 0))]
  | .next ch i k m => told D ch ++ [(m, stream ((D (Chain.next ch i k m).last).getD 0))]
def hist (D : Log) (l : Link) : List (Words Nw × Str) := l.past.elim [] (told D)

def Chained (D : Log) : Chain Srt → Prop
  | .first _ _ => True
  | .next ch i k _ => Chained D ch ∧ i = ch.num + 1 ∧ ∃ u, D ch.last = some u ∧ cv u = k
def Inv (D : Log) (l : Link) : Prop := ∀ ch ∈ l.past, Chained D ch ∧ ch.cls = l.cls ∧ D ch.last = some l.val

def Grows (D : Log) (l l' : Link) (n : ℕ) : Prop :=
  l'.cls = l.cls ∧ (Inv D l → Inv D l') ∧ (hist D l').length = (hist D l).length + n

variable {D : Log}

theorem Grows.refl (l : Link) : Grows D l l 0 := ⟨rfl, id, rfl⟩
theorem Grows.trans {a b c : Link} {m n : ℕ} (h : Grows D a b m) (h' : Grows D b c n) : Grows D a c (m + n) :=
  ⟨h'.1.trans h.1, h'.2.1 ∘ h.2.1, by rw [h'.2.2, h.2.2, Nat.add_assoc]⟩
theorem grows_msg (l : Link) (w : List Word) : Grows D l { l with msg := w } 0 := ⟨rfl, id, rfl⟩

theorem hist_closed {l : Link} {u : Val} (h : D l.next.last = some u) (r : ℕ) :
    hist D (l.closed u r) = hist D l ++ [(cut l.msg, stream u)] := by
  obtain ⟨c, _ | ch, v, _, m⟩ := l
  · show [(_, stream ((D _).getD 0))] = _
    erw [h]; rfl
  · show _ ++ [(_, stream ((D _).getD 0))] = _
    erw [h]; rfl

theorem grows_closed {l : Link} {u : Val} (h : D l.next.last = some u) (r : ℕ) : Grows D l (l.closed u r) 1 := by
  refine ⟨rfl, fun hi ch e => ?_, by rw [hist_closed h]; simp⟩
  obtain rfl : l.next = ch := Option.some.inj e
  refine ⟨?_, ?_, h⟩
  all_goals obtain ⟨c, _ | ch, v, _, m⟩ := l
  · trivial
  · exact ⟨(hi ch rfl).1, rfl, v, (hi ch rfl).2.2, rfl⟩
  · rfl
  · exact (hi ch rfl).2.1

def items (m : Words Nw) : ℕ → Item := fun _ j => m.at j
def parsed (tr : List (Words Nw × Str)) : List ((ℕ → Item) × Str) := tr.map fun a => (items a.1, a.2)
abbrev Q : Type 1 := FlatQ Item Str (ℕ → E2) Unit

def Ok (D : Log) (L : Link) (ws : ℕ → ℕ → ℕ → E2) (P : Set (ℕ × ℕ)) (q : Q) (l : Link) : Prop :=
  ∃ new, hist D L = hist D l ++ new ∧
    (∀ j < l.msg.length, j < Nw → ((new.map Prod.fst).headD (cut L.msg)).at j = l.msg.getD j 0) ∧
    q.Accepts ws (parsed new) (items (cut L.msg)) ∧ q.places ws (parsed new) (items (cut L.msg)) ⊆ P

theorem cut_at (l : List Word) {j : ℕ} (h : j < Nw) : (cut l).at j = l.getD j 0 := by
  simp [cut, Words.at, List.getD_eq_getElem?_getD, h]

variable {L l : Link} {ws : ℕ → ℕ → ℕ → E2} {P : Set (ℕ × ℕ)}

theorem ok_done : Ok D L ws P (.done (some ())) L :=
  ⟨[], by simp, fun _ _ h => cut_at _ h, rfl, Set.empty_subset _⟩

theorem ok_chal {C : Type} {μ : PMF C} {take : Str → C} {k : C → Q} {w : List Word} {u : Val} {r : ℕ}
    (h : D ({ l with msg := l.msg ++ w } : Link).next.last = some u)
    (hk : Ok D L ws P (k (take (stream u))) (({ l with msg := l.msg ++ w } : Link).closed u r)) :
    Ok D L ws P (.chal C μ take k) l := by
  obtain ⟨new, h1, -, h3, h4⟩ := hk
  rw [hist_closed h, List.append_assoc] at h1
  refine ⟨_, h1, fun j hj hN => ?_, h3, Set.union_subset (Set.empty_subset _) h4⟩
  show (cut (l.msg ++ w)).at j = _
  rw [cut_at _ hN, List.getD_append _ _ _ _ hj]

theorem ok_msg {M : Type} {d : Decode M} (hd : d.w ≤ 1280) {w : List Word} (hw : w.length = d.w) (hl : l.msg = [])
    {q q' : Q} (hq : ∀ m : Words Nw, d.pad 1280 hd (items m 0) = d.run (fun i => w.getD i 0) →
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

theorem ok_send {M : Type} {d : Decode M} (hd : d.w ≤ 1280) {w : List Word} (hw : w.length = d.w) (hl : l.msg = [])
    {k : M → Q} (hk : Ok D L ws P (k (d.run fun i => w.getD i 0)) { l with msg := l.msg ++ w }) :
    Ok D L ws P (.send M (d.pad 1280 hd) k) l :=
  ok_msg hd hw hl (fun m e => by rw [← e]; exact ⟨fun _ => rfl, rfl, rfl⟩) hk

theorem ok_commit {i : ℕ} {M : Type} {d : Decode M} (hd : d.w ≤ 1280) {w : List Word} (hw : w.length = d.w)
    (hl : l.msg = []) {k : M → Q} (hk : Ok D L ws P (k (d.run fun i => w.getD i 0)) { l with msg := l.msg ++ w }) :
    Ok D L ws P (.commit i M (d.pad 1280 hd) k) l :=
  ok_msg hd hw hl (fun m e => by rw [← e]; exact ⟨fun _ => rfl, rfl, rfl⟩) hk

theorem ok_read {i n : ℕ} {xs : Fin n → ℕ} {k : (Fin n → ℕ → E2) → Q} (hP : ∀ h, (i, xs h) ∈ P)
    (hk : Ok D L ws P (k fun h => ws i (xs h)) l) : Ok D L ws P (.read i n xs k) l := by
  obtain ⟨new, h1, h2, h3, h4⟩ := hk
  have hr : (Set.range fun h => (i, xs h)) ⊆ P := by rintro _ ⟨h, rfl⟩; exact hP h
  refine ⟨new, h1, h2, ?_⟩
  rcases new with _ | ⟨a, new⟩
  · exact ⟨h3, Set.union_subset hr h4⟩
  · exact ⟨h3, Set.union_subset (Set.union_subset hr (Set.union_subset_iff.1 h4).1) (Set.union_subset_iff.1 h4).2⟩

def NoSend : List Step → Prop
  | .msg _ :: _ => False
  | _ => True

theorem single_tail {M : Type} {d : Decode M} : ∀ {ss : List Step}, Single (.msg d :: ss) → Single ss ∧ NoSend ss
  | [], _ => ⟨trivial, trivial⟩
  | .msg _ :: _, h => h.elim
  | .draw _ :: _, h => ⟨h, trivial⟩

theorem walk_msg_step {A M : Type} (k : M → Prot A) (d : Decode M) (ss : List Step) (gs : List ℕ) :
    walk (.send M k) (.msg d :: ss) gs = recv d >>= fun m => walk (k m) ss gs := by
  rw [walk, dif_pos rfl]; rfl

theorem walk_draw_step {A C : Type} (μ : PMF C) (k : C → Prot A) (d : Decode C) (ss : List Step) (gv : ℕ) (gs : List ℕ) :
    walk (.chal C μ k) (.draw d :: ss) (gv :: gs) = draws gv d >>= fun c => walk (k c) ss gs := by
  rw [walk, dif_pos rfl]; rfl

theorem walk_sound {A : Type} {k : A → Iop (ℕ → E2) Unit} {rest r' : List Step} {x : A} {t' : Tx} :
    ∀ {p : Prot A} {ss : List Step} {gs : List ℕ} {t : Tx}, Follows p ss → AllFit 1280 102 ss → Single (ss ++ r') →
      (NoSend (ss ++ r') ∨ t.link.msg = []) → Yields D (walk p ss gs) t x t' →
      (Ok D L ws P (readQ 1280 102 (k x) rest) t'.link → Ok D L ws P (readQ 1280 102 (.after p k) (ss ++ rest)) t.link) ∧
        Grows D t.link t'.link (rounds ss) ∧ (NoSend r' ∨ t'.link.msg = []) ∧ t'.rows = t.rows ∧ t'.nodes = t.nodes
  | .done none, _, _, _, _, _, _, _, h => by
    rw [walk] at h
    exact (yields_refuse h).elim
  | .done (some s), ss, _, _, hf, _, _, hq, h => by
    obtain rfl : ss = [] := hf
    rw [walk] at h
    obtain ⟨rfl, rfl⟩ := yields_pure.1 h
    exact ⟨id, Grows.refl _, hq, rfl, rfl⟩
  | .send M c, _, gs, t, hf, ha, hs, hq, h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := follows_send_inv hf
    rw [walk_msg_step] at h
    obtain ⟨m, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨w, hw, rfl, e1, e2, e3⟩ := yields_recv h1
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    obtain ⟨a1, a2, a3, a4, a5⟩ := walk_sound (hf _) ha (single_tail hs).1 (.inl (single_tail hs).2) h2
    rw [e1] at a1 a2
    refine ⟨fun ho => ?_, by simpa [rounds] using (grows_msg _ _).trans a2, a3, a4.trans e2, a5.trans e3⟩
    rw [Iop.after, List.cons_append, readQ_send _ _ _ hd]
    exact ok_send hd hw (hq.resolve_left id) (a1 ho)
  | .chal C μ c, _, gs, t, hf, ha, hs, hq, h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := follows_chal_inv hf
    rcases gs with _ | ⟨gv, gs⟩
    · rw [walk] at h
      · exact (yields_refuse h).elim
      all_goals simp
    rw [walk_draw_step] at h
    obtain ⟨m, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨w, u, hd, -, hu, rfl, e1, e2, e3⟩ := yields_draws h1
    obtain ⟨a1, a2, a3, a4, a5⟩ := walk_sound (hf _) (allFit_cons.1 ha).2 hs (.inr (by rw [e1]; rfl)) h2
    rw [e1] at a1 a2
    refine ⟨fun ho => ?_, ?_, a3, a4.trans e2, a5.trans e3⟩
    · rw [Iop.after, List.cons_append, readQ_chal _ _ _ _ hd]
      exact ok_chal hu (a1 ho)
    · have := ((grows_msg t.link _).trans (grows_closed hu _)).trans a2
      rwa [show 0 + 1 + rounds ss = rounds (.draw d :: ss) by simp [rounds, Nat.add_comm]] at this

end Aggregate.Reader
