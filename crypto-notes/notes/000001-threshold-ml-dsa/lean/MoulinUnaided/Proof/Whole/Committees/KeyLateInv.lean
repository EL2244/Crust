import MoulinUnaided.Proof.Whole.Channels.KeyLateInv
import MoulinUnaided.Proof.Whole.Committees.KeyLateBase
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.After
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {text : Bool}
  {u : Notes N T} {z z' : B.sight.St} {v : Vault N T} {F F' : Table N T} {A : Ora N T → Prop}

def Partners (g : Ghost B.sight) (u : Notes N T) (z : B.sight.St) (v : Vault N T) (j : Party G) (t : Moulin.Engine.Task G) (r : T.Sid) : Prop :=
  ∀ i ∈ (crew t).erase j, (∃ c', g.Is z c' i t r) ∧ v.key (u.key (.inl r) j i) = v.key (u.key (.inl r) i j)
def Holds (g : Ghost B.sight) (u : Notes N T) (z : B.sight.St) (v : Vault N T) (F : Table N T) (n : Fin 4) (d : T.D)
    (π : Party G → Party G → T.Long) : Prop :=
  ∃ t r, g.root z d = some (t, r) ∧ g.passed z r ∧ ∀ a b, a < b → a ∈ t.old \ G.C → b ∈ t.old \ G.C →
    ∃ k, v.key (u.key (.inl r) a b) = .inr k ∧ F (.named k (.request n d)) = some (π a b)
theorem move (h : Inv g text u z v F) (hG : g.Grows z z') (hb : g.born z' = g.born z) (hr : g.rid z' = g.rid z)
    (hm : ∀ c, g.met z c → g.met z' c)
    (hm' : ∀ c, g.met z' c → g.met z c ∨ g.rid z c ≠ none ∧ ∀ j t r, g.Is z c j t r → Partners g u z v j t r)
    (hp : ∀ r, g.passed z r → g.passed z' r)
    (hp' : ∀ r, g.passed z' r → g.passed z r ∨ ∃ t, (crew t).Nonempty ∧ ∀ a ∈ crew t, ∃ c, g.Is z c a t r)
    (hs : ∀ n d π, g.stored z n d = some π → g.stored z' n d = some π)
    (hs' : text → ∀ n d π, g.stored z' n d = some π → g.stored z n d = some π ∨ Holds g u z' v F' n d π)
    (hF : Ext A F F') (h1 : ∀ k r i j, A (.named k (.encryption r i j)) → (u.rings (.inl r, i)).isSome)
    (h2 : ∀ k r, A (.named k (.pad r)) ∨ A (.named k (.share r)) → g.passed z' r)
    (h3 : ∀ k n d, A (.named k (.request n d)) → (g.stored z' n d).isSome) : Inv g text u z' v F' := by
  have hI : g.Is z' = g.Is z := by funext c j t r; simp only [Ghost.Is, hb, hr]
  refine { h with
    good := hG.good, rid := hr ▸ h.rid, own := hb ▸ h.own, ring := hI ▸ h.ring, once := hI ▸ h.once, named := hI ▸ h.named
    taken := hI ▸ h.taken, met := fun c j t r hc hm => ?_, unmet := fun c hc hm => ?_, unborn := by rw [hb, hr]; exact h.unborn
    sent := fun k e he => ?_, passed := fun r hr => ?_
    seals := fun k r i j hk => (hF.2 _ hk).elim (h.seals k r i j) (h1 k r i j), pads := fun k r hk => ?_
    waves := fun k n d hk => (hF.2 _ hk).elim (fun hk => ?_) (h3 k n d), stored := fun ht n d π hπ => ?_ }
  · rw [hI] at hc ⊢
    exact (hm' c hm).elim (h.met c j t r hc) fun h' => h'.2 j t r hc
  · rw [hr] at hc
    exact (hm' c hm).elim (h.unmet c hc) fun h' => h'.1 hc
  · obtain ⟨c, t, r, h1, h2, h3, h4, h5, h6⟩ := h.sent k e he
    exact ⟨c, t, r, hI ▸ h1, hG.root _ _ h2, h3, hG.logged _ _ _ _ h4, fun hn => hm c (h5 hn),
      fun a b c => hF.isSome (h6 a b c)⟩
  · rw [hI]; exact (hp' r hr).elim (h.passed r) id
  · rcases hk with hk | hk <;> rcases hF.2 _ hk with hk | hk
    exacts [hp r (h.pads k r (.inl hk)), h2 k r (.inl hk), hp r (h.pads k r (.inr hk)), h2 k r (.inr hk)]
  · obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 (h.waves k n d hk)
    rw [hs n d π hπ]; rfl
  · refine (hs' ht n d π hπ).elim (fun hπ => ?_) id
    obtain ⟨t, r, h1, h1', h2⟩ := h.stored ht n d π hπ
    refine ⟨t, r, hG.root _ _ h1, hp r h1', fun a b hab ha hb => ?_⟩
    obtain ⟨k, h3, h4⟩ := h2 a b hab ha hb
    exact ⟨k, h3, hF.1 _ _ h4⟩
theorem still (h : Inv g text u z v F) (hz : g.Still z z') (hF : Ext A F F')
    (h1 : ∀ k r i j, A (.named k (.encryption r i j)) → (u.rings (.inl r, i)).isSome)
    (h2 : ∀ k r, ¬ A (.named k (.pad r)) ∧ ¬ A (.named k (.share r))) (h3 : ∀ k n d, ¬ A (.named k (.request n d))) :
    Inv g text u z' v F' :=
  move h hz.toGrows hz.born hz.rid (fun _ => hz.met ▸ id) (fun _ h' => .inl (hz.met ▸ h')) (fun _ => hz.passed ▸ id)
    (fun _ h' => .inl (hz.passed ▸ h')) (fun _ _ _ => hz.stored ▸ id) (fun _ _ _ _ h' => .inl (hz.stored ▸ h')) hF h1
    (fun k r h' => h'.elim (absurd · (h2 k r).1) (absurd · (h2 k r).2)) fun k n d h' => absurd h' (h3 k n d)
theorem dropped (h : Inv g text u z v F) (l : List ℕ) : Inv g text { u with out := l } z v F := { h with }

theorem same_key (h : Inv g text u z v F) {c c' j i t r} (hj : g.Is z c j t r) (hi : g.Is z c' i t r) (hne : i ≠ j)
    (hm : g.met z c ∨ ¬ Keyed t j i) : v.key (u.key (.inl r) j i) = v.key (u.key (.inl r) i j) := by
  obtain ⟨ht, hj', -, -, hrec⟩ := h.own c j t hj.1
  have hi' := (h.own c' i t hi.1).2.1
  rcases hm with hm | hk
  · exact (h.met c j t r hj hm i (mem_erase.2 ⟨hne, hi'⟩)).2
  · obtain ⟨h1, h2, h3, h4, no, h5⟩ := record_pair (B := B) ht (mem_sdiff.1 hj').1 (mem_sdiff.1 hi').1 hne hk
    rw [h.taken c j t r hj no h5 i hk h1, h.taken c' i t r hi no h5 j h3 h2]
    obtain ⟨-, k, e1, e2, -⟩ := h.records no j (mem_sdiff.1 hj').2 (hrec no h5 h1) i
      (mem_erase.2 ⟨hne, mem_sdiff.2 ⟨h4, (mem_sdiff.1 hi').2⟩⟩)
    rw [e1, e2]

theorem keep_old {w w' : T.Sid ⊕ ℕ} {new} {a : Party G} (h : (u.rings (w', a)).isSome ∨ w' ≠ w) :
    (u.keep w new).rings (w', a) = u.rings (w', a) := by
  rcases h with h | h
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; simp [Notes.keep, hx]
  · simp [Notes.keep, h]
theorem keep_new {w : T.Sid ⊕ ℕ} {new} {a : Party G} (h : u.rings (w, a) = none) : (u.keep w new).rings (w, a) = new a := by
  simp [Notes.keep, h]
theorem kept (h : Inv g text u z v F) {t : Moulin.Engine.Task G} {r : T.Sid} (hc : ∀ a ∈ crew t, ∃ c, g.Is z c a t r ∧ g.met z c) (no : ℕ) :
    Inv g text (u.keep (.inr no) fun i => if i ∈ t.new then u.rings (.inl r, i) else none) z v F := by
  set u' := u.keep (.inr no) fun i => if i ∈ t.new then u.rings (.inl r, i) else none with hu
  have run (r' a) : u'.rings (.inl r', a) = u.rings (.inl r', a) := keep_old (.inr (by simp))
  have key (r') : u'.key (.inl r') = u.key (.inl r') := by funext a b; simp only [Notes.key, run]
  have old {no' a} (h' : (u.rings (.inr no', a)).isSome) : u'.rings (.inr no', a) = u.rings (.inr no', a) := keep_old (.inl h')
  refine { h with
    own := fun c j t' hb => ?_, ring := by simpa only [run] using h.ring, named := by simpa only [key] using h.named
    taken := fun c j t' r' hI no' hn i hk hj => ?_, records := fun no' a ha hs b hb => ?_
    met := by simpa only [key] using h.met, sent := by simpa only [key] using h.sent
    seals := by simpa only [run] using h.seals
    stored := by simpa only [key] using h.stored }
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.own c j t' hb
    exact ⟨h1, h2, h3, h4, fun no' hn hj => by rw [old (h5 no' hn hj)]; exact h5 no' hn hj⟩
  · rw [key, h.taken c j t' r' hI no' hn i hk hj]
    simp only [Notes.key, old ((h.own c j t' hI.1).2.2.2.2 no' hn hj)]
  · by_cases ho : (u.rings (.inr no', a)).isSome
    · obtain ⟨h1, h2⟩ := h.records no' a ha ho b hb
      simp only [Notes.key, old ho, old h1]
      exact ⟨h1, h2⟩
    obtain rfl : no' = no := by
      by_contra hn
      exact ho (keep_old (u := u) (w := .inr no) (w' := .inr no') (.inr (by simpa using hn)) ▸ hs)
    have ea := keep_new (new := fun i => if i ∈ t.new then u.rings (.inl r, i) else none) (Option.not_isSome_iff_eq_none.1 ho)
    have han : a ∈ t.new := by
      by_contra hn
      rw [hu, ea, if_neg hn] at hs; cases hs
    obtain ⟨hba, hb'⟩ := mem_erase.1 hb
    obtain ⟨hb1, hb2⟩ := mem_sdiff.1 hb'
    have hbn : b ∈ t.new := (home_of_new han).1 hb1
    have hob : ¬ (u.rings (.inr no', b)).isSome := fun h' => ho (h.records no' b hb2 h' a
      (mem_erase.2 ⟨hba.symm, mem_sdiff.2 ⟨(home_of_new hbn).2 han, ha⟩⟩)).1
    have eb := keep_new (new := fun i => if i ∈ t.new then u.rings (.inl r, i) else none) (Option.not_isSome_iff_eq_none.1 hob)
    rw [if_pos han] at ea; rw [if_pos hbn] at eb
    have hbc : b ∈ crew t := mem_sdiff.2 ⟨mem_union_right _ hbn, hb2⟩
    obtain ⟨c, hI, hm⟩ := hc a (mem_sdiff.2 ⟨mem_union_right _ han, ha⟩)
    obtain ⟨c', hI', -⟩ := hc b hbc
    obtain ⟨k, hk, hw⟩ := h.named c a t r hI b (mem_erase.2 ⟨hba, hbc⟩)
    have e := same_key h hI hI' hba (.inl hm)
    simp only [Notes.key] at hk e ⊢
    rw [hu, ea, eb]
    exact ⟨(h.ring r b).2 ⟨c', t, hI'⟩, k, hk, e ▸ hk, by rw [hw, min_comm, max_comm]⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.After
