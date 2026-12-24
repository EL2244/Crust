import Rime.Estimates.Repair.Proof.MoveKemGive
import Rime.Estimates.Repair.Proof.MoveKemRelF
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps]
theorem GoodF.gift {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {d : Gift G}
    {gl : List (Gift G)} (hg : addGift s.gifts d = some gl) (hn : d.2.1 ∈ s.near.map (·.1)) (hi : Honest d.2.2.1)
    (hq : Honest d.2.2.2.1) (hl : label s d ≠ none) : GoodF { s with gifts := gl } bk A B := by
  obtain ⟨egl, room⟩ := addGift_some hg
  by_cases hd : d ∈ s.gifts
  · rw [if_pos hd] at egl; subst egl; exact g
  · rw [if_neg hd] at egl; subst egl
    have mem : ∀ d', d' ∈ s.gifts ++ [d] ↔ d' ∈ s.gifts ∨ d' = d := by simp
    have ml : ∀ z, Moved s z → Moved { s with gifts := s.gifts ++ [d] } z :=
      fun z h => h.elim .inl fun ⟨d', hd', e⟩ => .inr ⟨d', (mem d').2 (.inl hd'), e⟩
    have mlF : ∀ z, MovedF s z → MovedF { s with gifts := s.gifts ++ [d] } z := fun z h => h.elim (fun h => .inl (ml z h)) .inr
    have nm : ¬ MovedF s (coinCell d) := by
      rintro ((⟨l, _, e⟩ | ⟨d', hd', e⟩) | ⟨o, _, e⟩)
      · exact coin_ne_kem _ _ e
      · exact hd (coinCell_inj e ▸ hd')
      · simp [coinCell] at e
    have nm' : ¬ Moved s (coinCell d) := fun h => nm (.inl h)
    have A0 : A (.inl (coinCell d)) = none := by
      rw [g.same _ nm]; exact g.fresh _ d.2.1 (shaped_coin hi hq) (g.disj _ hn) nm'
    obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.1 hl
    have B0 : B (.inr (.inr (l, d))) = none := by
      by_contra h
      obtain ⟨e, he, -, e2⟩ := g.coinMade l d h
      exact hd (e2 ▸ (g.made e he).1)
    refine ⟨g.keys, fun z hz => g.same z fun h => hz (mlF z h), g.seed, fun d' hd' => ?_, g.seedNone, g.coinMade,
      fun e he => ⟨(mem _).2 (.inl (g.made e he).1), (g.made e he).2⟩, g.nodup,
      fun z gid e hf hm => g.fresh z gid e hf fun h => hm (ml z h), g.pairs, fun d' hd' => ?_, g.signers, g.shown,
      fun d' => ?_, ?_, g.disj, ?_, g.keyFresh, g.keyNone⟩
    · rcases (mem d').1 hd' with h | rfl
      · exact g.coin d' h
      · exact ⟨l, hl', by rw [A0, B0]; rfl⟩
    · rcases (mem d').1 hd' with h | rfl
      · exact g.gifts d' h
      · exact ⟨hn, hi, hq, hl⟩
    · show ((s.gifts ++ [d]).countP fun y => (y.2.1, y.2.2.2) = (d'.2.1, d'.2.2.2)) ≤ M.perKey
      rw [List.countP_append, List.countP_singleton]
      by_cases e : (d.2.1, d.2.2.2) = (d'.2.1, d'.2.2.2)
      · have := room hd; rw [e] at this; rw [if_pos (decide_eq_true e)]; omega
      · rw [if_neg (by simpa using e)]; exact g.cap d'
    · show (s.gifts ++ [d]).Nodup
      exact List.Nodup.append g.giftsNodup (List.nodup_singleton d) (by simpa using hd)
    · exact g.sent.imp fun {o e} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by
        show (s.gifts ++ [d])[o.m]? = some e.2.1
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h2
        rw [List.getElem?_append_left hlt]; exact h2, h3, h4, h5⟩
theorem GoodF.setSame {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {z : Spot G}
    (hz : markF (T := T) (.inl z) = false) (v : Spot.Ans z) :
    GoodF s bk (update A (.inl z) (some v)) (update B (.inl (.inl z)) (some v)) := by
  have nm : ∀ z', MovedF s z' → z' ≠ z := fun z' h e => by
    have := g.moved h; rw [e] at this; rw [this] at hz; cases hz
  have nk : ∀ m, Spot.key m ≠ z := fun m e => by subst e; simp [markF, isKey] at hz
  refine ⟨g.keys, fun z' hz' => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn => ?_, fun e he => ?_, g.nodup,
    fun z' gid e hf hm => ?_, g.pairs, g.gifts, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj, ?_, fun m hm => ?_,
    fun m => ?_⟩
  · by_cases e : z' = z
    · subst e; simp only [update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e)]; exact g.same z' hz'
  · rw [update_of_ne (by simpa using nm _ (.inl (.inl ⟨l, hl, rfl⟩))), update_of_ne (by simp)]; exact g.seed l hl
  · obtain ⟨l, e, h⟩ := g.coin d hd
    exact ⟨l, e, by rw [update_of_ne (by simpa using nm _ (.inl (.inr ⟨d, hd, rfl⟩))), update_of_ne (by simp)]; exact h⟩
  · rw [update_of_ne (by simp)]; exact g.seedNone l hl
  · rw [update_of_ne (by simp)] at hn; exact g.coinMade l d hn
  · obtain ⟨h1, h2, x, m, h3, h4, h5, h6⟩ := g.made e he
    exact ⟨h1, h2, x, m, by rw [update_of_ne (by simp)]; exact h3, by rw [update_of_ne (by simp)]; exact h4, h5, h6⟩
  · have : z' ≠ z := fun h => by subst h; simp [markF, e] at hz
    rw [update_of_ne (by simpa using this)]; exact g.fresh z' gid e hf hm
  · obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
    exact ⟨h1, x, by rw [update_of_ne (by simp)]; exact h2, h3⟩
  · exact g.sent.imp fun {o e} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, by rw [update_of_ne (by simpa using nk o.m)]; exact h5⟩
  · rw [update_of_ne (by simpa using nk m)]; exact g.keyFresh m hm
  · rw [update_of_ne (by simpa using nk m)]; exact g.keyNone m
omit M in
theorem forall₂_imp_mem {γ δ : Type} {R S : γ → δ → Prop} {l₁ : List γ} {l₂ : List δ} (h : List.Forall₂ R l₁ l₂)
    (k : ∀ a b, a ∈ l₁ → R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (k _ _ (List.mem_cons_self ..) r) (ih fun a b ha => k a b (List.mem_cons_of_mem _ ha))
omit M in
theorem forall₂_snoc {γ δ : Type} {R : γ → δ → Prop} {l₁ : List γ} {l₂ : List δ} {a : γ} {b : δ}
    (h : List.Forall₂ R l₁ l₂) (r : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact .cons r .nil
  | cons h _ ih => exact .cons h ih
theorem GoodF.encF {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {k n m : ℕ} {h : Home G}
    {gid : Dig} {i q : Party G} {ek : G.W.kem.EK} (hm : s.gifts[m]? = some (h, gid, i, q, ek))
    (hl : label s (h, gid, i, q, ek) = some (k, gid, q)) (hnew : bk.again (k, gid, q) (h, gid, i, q, ek) = none)
    (hsent : ∀ o ∈ s.sent, o.m ≠ m) {x : Dig} (hx : B (.inr (.inl (k, gid, q))) = some x) (mm : Key × Key) :
    GoodF { s with sent := s.sent ++ [⟨m, k, gid, i, q, (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, n⟩] }
      { bk with made := bk.made ++ [((k, gid, q), (h, gid, i, q, ek), (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, mm.2)] }
      (update (update A (.inl (coinCell (h, gid, i, q, ek))) (some mm.1)) (.inl (.key m)) (some mm.2))
      (update B (.inr (.inr ((k, gid, q), (h, gid, i, q, ek)))) (some mm)) := by
  have notmade : ∀ e ∈ bk.made, ¬ (e.1 = (k, gid, q) ∧ e.2.1 = (h, gid, i, q, ek)) := fun e he h' => by
    unfold Lasting.Book.again at hnew
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hnew
    exact hnew e he (by simpa using h')
  have hd : (h, gid, i, q, ek) ∈ s.gifts := List.mem_of_getElem? hm
  have kc : ∀ d : Gift G, (Sum.inl (coinCell d) : Z3 T) ≠ Sum.inl (Spot.key m) := by simp [coinCell]
  have kk : ∀ l : Lab G, (Sum.inl (kemCell l) : Z3 T) ≠ Sum.inl (Spot.key m) := by simp [kemCell]
  have kc2 : ∀ (d : Gift G) (m' : ℕ), (Sum.inl (Spot.key m') : Z3 T) ≠ Sum.inl (coinCell d) := by simp [coinCell]
  have mc : ∀ l : Lab G, (Sum.inl (kemCell l) : Z3 T) ≠ Sum.inl (coinCell (h, gid, i, q, ek)) :=
    fun l => by simpa using (coin_ne_kem _ l).symm
  have ml : ∀ z, Moved { s with sent := s.sent ++ [⟨m, k, gid, i, q, (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, n⟩] } z ↔ Moved s z :=
    fun z => Iff.rfl
  have mvk : MovedF { s with sent := s.sent ++ [⟨m, k, gid, i, q, (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, n⟩] } (Spot.key m) :=
    .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  have mvc : Moved s (coinCell (h, gid, i, q, ek)) := .inr ⟨_, hd, rfl⟩
  refine ⟨g.keys, fun z hz => ?_, fun l hl' => ?_, fun d hd' => ?_, fun l hl' => ?_, fun l d hn => ?_, fun e he => ?_, ?_,
    fun z gid' e hf hm' => ?_, g.pairs, g.gifts, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj, ?_, fun m' hm' => ?_,
    fun m' => ?_⟩
  · have h1 : z ≠ Spot.key m := fun e => hz (e ▸ mvk)
    have h2 : z ≠ coinCell (h, gid, i, q, ek) := fun e => hz (.inl (e ▸ mvc))
    rw [update_of_ne (by simpa using h1), update_of_ne (by simpa using h2), update_of_ne (by simp)]
    exact g.same z fun h' => hz (h'.elim .inl fun ⟨o, ho, e⟩ => .inr ⟨o, List.mem_append_left _ ho, e⟩)
  · rw [update_of_ne (kk l), update_of_ne (mc l), update_of_ne (by simp)]; exact g.seed l hl'
  · obtain ⟨l', e, h'⟩ := g.coin d hd'
    by_cases ed : d = (h, gid, i, q, ek)
    · subst ed; rw [hl] at e; cases e
      refine ⟨_, hl, ?_⟩
      rw [update_of_ne (kc _)]; simp only [update_self]; rfl
    · refine ⟨l', e, ?_⟩
      rw [update_of_ne (kc _), update_of_ne (by simpa using fun e' => ed (coinCell_inj e')),
        update_of_ne (by simpa using fun _ => ed)]; exact h'
  · rw [update_of_ne (by simp)]; exact g.seedNone l hl'
  · by_cases e : (l, d) = ((k, gid, q), (h, gid, i, q, ek))
    · cases e; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
    · rw [update_of_ne (by simpa using e)] at hn
      obtain ⟨e', he', h1, h2⟩ := g.coinMade l d hn
      exact ⟨e', List.mem_append_left _ he', h1, h2⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2, x', m', h3, h4, h5, h6⟩ := g.made e he
      refine ⟨h1, h2, x', m', by rw [update_of_ne (by simp)]; exact h3, ?_, h5, h6⟩
      rw [update_of_ne (by simpa using fun a b => notmade e he ⟨a, b⟩)]; exact h4
    · rw [List.mem_singleton] at he; subst he
      exact ⟨hd, hl, x, mm, by rw [update_of_ne (by simp)]; exact hx, by simp, rfl, rfl⟩
  · show ((bk.made ++ [((k, gid, q), (h, gid, i, q, ek), (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, mm.2)]).map
      fun e => (e.1, e.2.1)).Nodup
    rw [List.map_append]
    refine List.Nodup.append g.nodup (List.nodup_singleton _) ?_
    simp only [List.map_cons, List.map_nil, List.disjoint_singleton, List.mem_map, not_exists, not_and]
    intro e he h'; exact notmade e he ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rw [update_of_ne (by simp)]; exact g.fresh z gid' e hf hm'
  · obtain ⟨h1, x', h2, h3⟩ := g.shown y hy
    exact ⟨h1, x', by rw [update_of_ne (by simp)]; exact h2, h3⟩
  · refine forall₂_snoc (forall₂_imp_mem g.sent fun o e ho ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, ?_⟩)
      ⟨rfl, hm, rfl, rfl, by simp only [update_self]⟩
    rw [update_of_ne (by simpa using hsent o ho), update_of_ne (kc2 _ _)]; exact h5
  · have hm'' : m' ≠ m := fun e => hm' _ (List.mem_append_right _ (List.mem_singleton_self _)) e.symm
    rw [update_of_ne (by simpa using hm''), update_of_ne (kc2 _ _)]
    exact g.keyFresh m' fun o ho => hm' o (List.mem_append_left _ ho)
  · rw [update_of_ne (by simp)]; exact g.keyNone m'
end Rime.Estimates.Repair.Moves.Kem
