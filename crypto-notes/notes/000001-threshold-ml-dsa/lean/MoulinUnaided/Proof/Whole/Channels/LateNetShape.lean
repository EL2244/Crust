import MoulinUnaided.Proof.Whole.Channels.LateNetSame
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b b' : Book G It} {v v' : View G It} {l l' : List (Party G × Digest G)}

variable (A B) in
structure Book.Shaped (b : Book G It) (l : List (Party G × Digest G)) : Prop where
  sync : l.map (fun y => (y.1, y.2.1)) = b.runs.map fun y => (y.seat, y.task)
  runs : ∀ c ρ y, b.rid c = some ρ → l[c]? = some y → y.2.2 ≠ [] ∧ b.Right A y.2.1 ρ (y.1 ∈ y.2.1.old) y.2.2
  gates : ∀ g ∈ b.gates, b.Holds A g
  held : ∀ a ∈ b.held, b.Holds A a
  names : ∀ y ∈ b.names, y.2.2 ∈ b.held ∧ ∃ r, ∃ g ∈ b.gates[r]?, g.rid = y.2.2.rid ∧
    y.2.1 = B.made ((b.gates.take (r + 1)).map (·.d.1)) r (y.2.2.after.map (·.1)).reduceOption
  listed : ∀ j, (b.listed.filter (·.1 = j)).length ≤ #{c ∈ range b.runs.length | (b.rid c).isSome}
theorem shaped_empty : (Book.empty : Book G It).Shaped A B [] := ⟨rfl, nofun, nofun, nofun, nofun, fun _ => Nat.zero_le _⟩
theorem Book.Holds.mono (le : b.Le b') {a} (h : b.Holds A a) : b'.Holds A a :=
  ⟨let ⟨c, h1, y, h2, h3⟩ := h.run; ⟨c, le.rid _ _ h1, y, prefix_get le.runs h2, h3⟩, h.some, h.right.mono le id, h.named⟩
theorem digs_get {c z} (h : b.sees v c = some z) : v.digs[c]? = some (z.1.seat, z.2.1) := by
  rw [View.digs, List.getElem?_map, (of_sees h).2.1]; rfl
theorem Book.Shaped.sees (h : b.Shaped A B v.digs) {c z ρ} (hz : b.sees v c = some z) (hρ : b.rid c = some ρ) (old : Bool)
    (ho : old → z.1.seat ∈ z.1.task.old) (after) (ha : ∀ x ∈ after, x.1.isSome → x.2 = none) : b.Holds A ⟨old, z.2.1, ρ, after⟩ :=
  let ⟨h1, h2⟩ := h.runs c ρ _ hρ (digs_get hz)
  ⟨⟨c, hρ, z.1, (of_sees hz).1, (of_sees hz).2.2⟩, h1, h2.mono (.refl _) fun e => decide_eq_true ((of_sees hz).2.2 ▸ ho e), ha⟩
theorem past_named (L : List It) : ∀ x ∈ past L, x.1.isSome → x.2 = none := by
  simp only [past, List.mem_append, List.mem_map, List.mem_singleton]
  rintro _ (⟨_, _, rfl⟩ | rfl) _ <;> rfl
theorem past_items (L : List It) : ((past L).map (·.1)).reduceOption = L := by
  induction L with
  | nil => rfl
  | cons x L ih => exact congrArg (x :: ·) ih
theorem Book.Shaped.adds (h : b.Shaped A B l) (le : b.Le b') (e1 : b'.runs = b.runs) (e2 : b'.rid = b.rid) (e3 : b'.gates = b.gates)
    (e4 : b'.listed = b.listed) (hh : ∀ a ∈ b'.held, a ∈ b.held ∨ b.Holds A a) (hn : ∀ y ∈ b'.names, y ∈ b.names ∨ y.2.2 ∈ b'.held ∧
      ∃ r, ∃ g ∈ b.gates[r]?, g.rid = y.2.2.rid ∧ y.2.1 = B.made ((b.gates.take (r + 1)).map (·.d.1)) r (y.2.2.after.map (·.1)).reduceOption) :
    b'.Shaped A B l :=
  ⟨e1 ▸ h.sync, fun c ρ y h1 h2 => let ⟨a, a'⟩ := h.runs c ρ y (e2 ▸ h1) h2; ⟨a, a'.mono le id⟩, fun g hg => (h.gates g (e3 ▸ hg)).mono le,
    fun a ha => ((hh a ha).elim (h.held a) id).mono le,
    fun y hy => e3 ▸ (hn y hy).elim (fun hy => ⟨le.held (h.names y hy).1, (h.names y hy).2⟩) id, e1 ▸ e2 ▸ e4 ▸ h.listed⟩
theorem cons_or {a : Hold G It} (ha : b.Holds A a) : ∀ a' ∈ a :: b.held, a' ∈ b.held ∨ b.Holds A a' :=
  fun _ h => (List.mem_cons.1 h).elim (fun e => .inr (e ▸ ha)) .inl
theorem Book.Shaped.echo (h : b.Shaped A B l) {j n a x r L} (ha : b.Holds A a) (hn : n = .inr .stored → ∃ g ∈ b.gates[r]?, g.rid = a.rid ∧
    (a.after.map (·.1)).reduceOption = L) : (b.echo A B j n a x r L).2.Shaped A B l := by
  refine h.adds (echo_le ..) rfl rfl rfl rfl (cons_or ha) fun y hy => ?_
  simp only [Book.echo] at hy
  split_ifs at hy with e
  · obtain ⟨g, h1, h2, h3⟩ := hn e
    exact (List.mem_cons.1 hy).symm.imp id fun e => by subst e; exact ⟨List.mem_cons_self, r, g, h1, h2, h3 ▸ rfl⟩
  · exact .inl hy
theorem Book.Shaped.holds (h : b.Shaped A B v.digs) {r j y} (hy : b.through v r j = some y) (f : ℕ → Piece) (L) :
    b.Holds A (Book.holds { b with last := f } y L) ∧ ((Book.holds { b with last := f } y L).after.map (·.1)).reduceOption = L := by
  obtain ⟨h1, h2, -, -, -, e, h3⟩ := of_through hy
  unfold Book.holds
  split
  · exact ⟨{ h.gates _ (List.mem_of_getElem? h1) with named := past_named L }, past_items L⟩
  · exact ⟨h.sees h3 h2 false nofun _ fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ nofun) (past_named L x), past_items L⟩
theorem write_wrote (y : Started G) (ns : Party G → Piece) (f) : Book.Wrote { b with
      rid := f
      listed := ((parties y.task).filter fun j => (b.write j (ns j)).isRight).map (fun j => (j, ns j)) ++ b.listed } y.task
    (y.named, (parties y.task).map ns) fun j => if j ∈ y.task.old ∪ y.task.new then b.write j (ns j) else .inr 0 := by
  refine ⟨ns, rfl, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  swap; · rfl
  rcases h : b.runs.findIdx? fun z => z.seat = j ∧ z.nonce = ns j with _ | c
  · have e : b.write j (ns j) = .inr (ns j).val := by rw [Book.write, h]; rfl
    exact .inr ⟨e, List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨mem_seats.2 hj, by rw [e]; rfl⟩, rfl⟩)⟩
  · obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    exact .inl ⟨c, by rw [Book.write, h]; rfl, _, List.getElem?_eq_getElem hl, of_decide_eq_true hp⟩
theorem nodup_seats (t : Moulin.Engine.Task G) : (parties t).Nodup :=
  List.nodup_append.2 ⟨sort_nodup _ _, sort_nodup _ _, fun a ha b hb e => (mem_sdiff.1 ((mem_sort _).1 hb)).2 (e ▸ (mem_sort _).1 ha)⟩
theorem Book.Shaped.shift (h : b.Shaped A B v.digs) (so : b.Sound A nb B) {c r ns held off z} (hz : b.sees v c = some z)
    (hs : Shifts v.digs l' (Deed.reply (It := It) (O := B.Other) c (b.rewrite A z.1 z.2.1 r ns) held off)) : b.Shaped A B l' := by
  rcases hs with rfl | ⟨y, hy, rfl⟩; · exact h
  cases (digs_get hz).symm.trans hy
  refine { h with sync := ?_, runs := fun c' ρ y h1 h2 => ?_ }
  · rw [List.map_set, ← h.sync]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_set]
    split_ifs with h1 h2
    · rw [← h1, List.getElem?_map, digs_get hz]; rfl
    · rw [← h1, List.getElem?_eq_none (not_lt.1 h2)]
    · rfl
  · by_cases hc : c = c'
    · subst hc
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy).1] at h2
      cases h2
      obtain ⟨a, a'⟩ := h.runs c ρ _ h1 hy
      have ht := (of_sees hz).2.2
      obtain ⟨y', hy', ns', rfl, -⟩ := so.rid c ρ h1
      cases (of_sees hz).1.symm.trans hy'
      refine ⟨nofun, by simp [Book.rewrite, a], fun hh => by simp [Book.rewrite, ← ht, hh], fun hh ho => ?_, a'⟩
      simp only [Book.rewrite, ← ht, hh, not_true, if_false, of_decide_eq_true ho, if_true, valued, a]
    · exact h.runs c' ρ y h1 ((List.getElem?_set_ne hc).symm.trans h2)
theorem Noting.shaped {o N x n off y} (hs : b.Sound A nb B) (h : b.Shaped A B v.digs) (hd : b.deed A B nb v off x = some y)
    (sh : Shifts v.digs v'.digs y) (hg : v.runs.length < v'.runs.length → ∃ j t name, x = .start j t name ∧
      n.2.runs = b.runs ++ [⟨j, t, named B t name, N⟩]) (hg' : ¬ v.runs.length < v'.runs.length → n.2.runs = b.runs)
    (hn : Noting A B b v v' o N x n) : n.2.Shaped A B v'.digs := by
  have le := hn.le
  have pad (w) (e : v'.digs = v.digs) : (b.pad A B w).2.Shaped A B v'.digs := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e' | ⟨_, _, _, _, _, e'⟩ <;> rw [e', e]
    exacts [h, h.adds { Book.Le.refl b with } rfl rfl rfl rfl (fun _ => .inl) fun _ => .inl]
  have len : v.digs.length = b.runs.length := by simpa using congrArg List.length h.sync
  cases hn with
  | idle =>
    cases x with
    | start j t name =>
      cases (Option.ite_none_right_eq_some.1 hd).2
      rcases sh with e | e
      · exact e ▸ h
      · obtain ⟨_, _, _, -, e'⟩ := hg (by simpa [View.digs] using (congrArg List.length e).symm.le)
        simp at e'
    | reply c r ns held => obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hd; exact h.shift hs hz sh
    | gate c => obtain ⟨_, _, _, -, -, -, -, rfl, -⟩ := of_deed_gate hd; exact sh ▸ h
    | other => cases hd; exact sh ▸ h
    | early => cases hd
    | _ => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact sh ▸ h
  | started j t name =>
    cases (Option.ite_none_right_eq_some.1 hd).2
    rcases sh with e | e
    · simpa using hg' (by simpa [View.digs] using (congrArg List.length e).le)
    refine ⟨by simp [e, h.sync], fun c ρ y h1 h2 => ?_, fun g hg => (h.gates g hg).mono le, fun g hg => (h.held g hg).mono le, h.names,
      fun i => (h.listed i).trans (card_le_card (filter_subset_filter _ (range_subset_range.2 (by simp))))⟩
    obtain ⟨y', hy', -⟩ := hs.rid c ρ h1
    rw [e, List.getElem?_append_left (len ▸ (List.getElem?_eq_some_iff.1 hy').1)] at h2
    exact ⟨(h.runs c ρ y h1 h2).1, (h.runs c ρ y h1 h2).2.mono le id⟩
  | first c r ns held y d e d' x _ h1 h2 h3 _ h5 h6 =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hd
    cases h1.symm.trans hz
    have h' := h.shift hs hz sh
    rcases sh with e | ⟨y', hy', e⟩
    · cases (digs_get h1).symm.trans (e ▸ digs_get h3); exact (h6 h2).elim
    cases (digs_get h1).symm.trans hy'
    have e' := digs_get h3
    rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy').1] at e'
    cases e'
    have ht := (of_sees h1).2.2
    let b₁ : Book G It := { b with
      rid := Function.update b.rid c (y.named, (parties y.task).map ns)
      listed := ((parties y.task).filter fun j => (b.write j (ns j)).isRight).map (fun j => (j, ns j)) ++ b.listed }
    have le₁ : b.Le b₁ := { le with names := .refl _, sent := List.suffix_rfl, held := .refl _ }
    have right : b₁.Right A d.1 (y.named, (parties y.task).map ns) (y.seat ∈ d.1.old) (b.rewrite A y d r ns :: d.2) := by
      dsimp only at ht
      refine ⟨by simpa [Book.rewrite, h2, ht] using write_wrote y ns _, fun hh => by simp [Book.rewrite, ← ht, hh], fun hh ho => ?_, h2 ▸ trivial⟩
      simp only [Book.rewrite, ← ht, hh, not_true, if_false, of_decide_eq_true ho, if_true, valued, h2]
    have h₁ : b₁.Shaped A B v'.digs := by
      refine ⟨h'.sync, fun c' ρ y' a a' => ?_, fun g hg => (h.gates g hg).mono le₁, fun g hg => (h.held g hg).mono le₁, h.names, fun i => ?_⟩
      · by_cases hc : c' = c
        · subst hc
          cases (Function.update_self ..).symm.trans a
          cases (digs_get h3).symm.trans a'
          exact ⟨nofun, right⟩
        · have := h'.runs c' ρ y' ((Function.update_of_ne hc ..).symm.trans a) a'
          exact ⟨this.1, this.2.mono le₁ id⟩
      · have one : ((((parties y.task).filter fun j => (b.write j (ns j)).isRight).map fun j => (j, ns j)).filter (·.1 = i)).length ≤ 1 := by
          rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
          exact (List.countP_mono_left (p := _) (q := (· == i)) (by simp)).trans
            (List.nodup_iff_count_le_one.1 ((nodup_seats _).filter _) i)
        rw [List.filter_append, List.length_append, add_comm]
        refine (add_le_add (h.listed i) one).trans (card_lt_card ⟨fun c' hc => ?_, fun hc => ?_⟩)
        · obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hc).2
          exact mem_filter.2 ⟨(mem_filter.1 hc).1, by rw [le₁.rid _ _ hρ]; rfl⟩
        · have := (mem_filter.1 (hc (mem_filter.2 ⟨mem_range.2 (List.getElem?_eq_some_iff.1 (of_sees h1).1).1, by simp [b₁]⟩))).2
          rw [h5] at this; cases this
    exact h₁.echo (Book.Shaped.sees (z := (y, _, some .one)) h₁ h3 (Function.update_self ..) _ of_decide_eq_true _ nofun) nofun
  | next c r ns held y d e d' e' ρ n x _ h1 _ h3 h4 =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hd
    have h' := h.shift hs hz sh
    have h₁ : Book.Shaped A B { b with met := if e = some .one then c :: b.met else b.met } v'.digs :=
      h'.adds { Book.Le.refl b with met := by dsimp only; split <;> simp } rfl rfl rfl rfl (fun _ => .inl) fun _ => .inl
    have ha := h₁.sees (z := (y, d', e')) h3 h4 (y.seat ∈ y.task.old) of_decide_eq_true [] nofun
    rcases next_cases (A := A) (B := B) (b := { b with met := if e = some .one then c :: b.met else b.met }) (c := c) (j := y.seat) n
      ⟨y.seat ∈ y.task.old, d', ρ, []⟩ x with e | ⟨_, _, _, e⟩ <;> rw [e]
    · exact h₁.adds { Book.Le.refl _ with held := List.subset_cons_self _ _ } rfl rfl rfl rfl (cons_or ha) fun _ => .inl
    · exact h₁.echo ha nofun
  | gated c z ρ _ h1 h2 =>
    obtain ⟨z', ρ', _, h3, -, -, -, rfl, ha⟩ := of_deed_gate hd
    cases h1.symm.trans h3
    obtain ⟨z', hz', -⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨hz', ho⟩ := Option.filter_eq_some_iff.1 hz'
    cases h1.symm.trans hz'
    rw [show v'.digs = v.digs from sh]
    refine { h with
      runs := fun c ρ y a a' => ⟨(h.runs c ρ y a a').1, (h.runs c ρ y a a').2.mono le id⟩, held := fun g hg => (h.held g hg).mono le
      gates := fun g hg => ((List.mem_append.1 hg).elim (h.gates g) fun hg => ?_).mono le, names := fun y hy => ?_ }
    · cases List.mem_singleton.1 hg
      exact h.sees h1 h2 true (fun _ => (of_decide_eq_true ho).1) [] nofun
    · obtain ⟨a, r, g, a1, a2, a3⟩ := h.names y hy
      exact ⟨a, r, g, prefix_get le.gates a1, a2, by rw [List.take_append_of_le_length (List.getElem?_eq_some_iff.1 a1).1, a3]⟩
  | opened | turned => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact pad _ sh
  | told r j x y e m h1 =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [show v'.digs = v.digs from sh]
    exact h.echo (h.holds h1 b.last _).1 fun _ => ⟨_, (of_through h1).1, (holds_rid ..).symm, (h.holds h1 b.last _).2⟩
  | offered r j l g last y h1 | took r j l g last y _ h1 =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨h2, rfl⟩ := of_decide_eq_true (Option.filter_eq_some_iff.1 ha).2
    rw [show v'.digs = v.digs from sh]
    obtain ⟨-, h3, -, -, -, e, h4⟩ := of_through h1
    have ho : b.Holds A (DigestLayer.offered y (v.items r j) l none) := h.sees h4 h3 false nofun _ fun x hx => (List.mem_append.1 hx).elim
      (fun hx => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact fun _ => h2 z hz) fun hx => by
        split_ifs at hx; exacts [List.mem_singleton.1 hx ▸ nofun, past_named _ x hx]
    have h₁ (f) : Book.Shaped A B { b with held := DigestLayer.offered y (v.items r j) l none :: b.held, last := f } v.digs :=
      h.adds { Book.Le.refl _ with held := List.subset_cons_self _ _ } rfl rfl rfl rfl (cons_or ho) fun _ => .inl
    first
    | exact h₁ b.last
    | subst_vars
      exact (h₁ _).echo ((h₁ _).holds h1 _ _).1 fun _ => ⟨_, (of_through h1).1, (holds_rid ..).symm, ((h₁ b.last).holds h1 _ _).2⟩
end MoulinUnaided.Whole.DigestLayer
