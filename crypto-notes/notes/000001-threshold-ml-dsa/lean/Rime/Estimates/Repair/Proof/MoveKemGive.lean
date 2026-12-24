import Common.OracleGames.Proof.ReprogramWhole
import Rime.Estimates.Repair.Proof.MoveKemPub
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]
omit M in
theorem unif_fst {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] : (unif (X × Y)).map Prod.fst = unif X := by
  have := Reprogram.unif_prod (A := X) (B := Y) fun x => PMF.pure x.1
  exact this.trans (by simp)
section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
  {A : Tab V} {B : Tab V'} {I : α → Tab V → β → Tab V' → Prop}
omit M in
theorem LC.readL {z : Z} {v : V z} {f : V z → Prog Z V α} {p' : Prog Z' V' β} (h : A z = some v)
    (k : LC ν ν' (f v) A p' B I) : LC ν ν' (call z >>= f) A p' B I := fun F F' le => by
  rw [lazyT_bind, show (call z : Prog Z V _) = .ask z .ret from rfl, lazyT_ask_some _ h, lazyT_ret, PMF.pure_bind]
  exact k F F' le
omit M in
theorem LC.readR {z' : Z'} {v' : V' z'} {p : Prog Z V α} {f' : V' z' → Prog Z' V' β} (h : B z' = some v')
    (k : LC ν ν' p A (f' v') B I) : LC ν ν' p A (call z' >>= f') B I := fun F F' le => by
  rw [lazyT_bind (p := call z'), show (call z' : Prog Z' V' _) = .ask z' .ret from rfl, lazyT_ask_some _ h, lazyT_ret,
    PMF.pure_bind]
  exact k F F' le
end
omit M in
theorem coinCell_inj {d d' : Gift G} (h : coinCell d = coinCell d') : d = d' := by
  obtain ⟨h₀, gid, i, q, ek⟩ := d; obtain ⟨h₀', gid', i', q', ek'⟩ := d'
  simp only [coinCell, Spot.mend.injEq, Mend.coin.injEq] at h
  obtain ⟨rfl, rfl, ei, eq, rfl⟩ := h
  have : i = i' := Fin.ext (by unfold number at ei; omega)
  have : q = q' := Fin.ext (by unfold number at eq; omega)
  subst_vars; rfl
theorem addGift_some {l gl : List (Gift G)} {x : Gift G} (h : addGift l x = some gl) :
    gl = (if x ∈ l then l else l ++ [x]) ∧ (x ∉ l → (l.countP fun y => (y.2.1, y.2.2.2) = (x.2.1, x.2.2.2)) < M.perKey) := by
  unfold addGift within at h; split_ifs at h with h1 h2 <;> simp_all
theorem Good.gift {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {d : Gift G}
    {gl : List (Gift G)} (hg : addGift s.gifts d = some gl) (hn : d.2.1 ∈ s.near.map (·.1)) (hi : Honest d.2.2.1)
    (hq : Honest d.2.2.2.1) (hl : label s d ≠ none) : Good { s with gifts := gl } bk A B := by
  obtain ⟨egl, room⟩ := addGift_some hg
  by_cases hd : d ∈ s.gifts
  · rw [if_pos hd] at egl; subst egl; exact g
  · rw [if_neg hd] at egl; subst egl
    have mem : ∀ d', d' ∈ s.gifts ++ [d] ↔ d' ∈ s.gifts ∨ d' = d := by simp
    have ml : ∀ z, Moved s z → Moved { s with gifts := s.gifts ++ [d] } z :=
      fun z h => h.elim .inl fun ⟨d', hd', e⟩ => .inr ⟨d', (mem d').2 (.inl hd'), e⟩
    have nm : ¬ Moved s (coinCell d) := by
      rintro (⟨l, _, e⟩ | ⟨d', hd', e⟩)
      · exact coin_ne_kem _ _ e
      · exact hd (coinCell_inj e ▸ hd')
    have A0 : A (.inl (coinCell d)) = none := by
      rw [g.same _ nm]; exact g.fresh _ d.2.1 (shaped_coin hi hq) (g.disj _ hn) nm
    obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.1 hl
    have B0 : B (.inr (.inr (l, d))) = none := by
      by_contra h
      obtain ⟨e, he, -, e2⟩ := g.coinMade l d h
      exact hd (e2 ▸ (g.made e he).1)
    refine ⟨g.keys, fun z hz => g.same z fun h => hz (ml z h), g.seed, fun d' hd' => ?_, g.seedNone, g.coinMade,
      fun e he => ⟨(mem _).2 (.inl (g.made e he).1), (g.made e he).2⟩, g.nodup,
      fun z gid e hf hm => g.fresh z gid e hf fun h => hm (ml z h), g.pairs, fun d' hd' => ?_, g.signers, g.shown,
      fun d' => ?_, ?_, g.disj⟩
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
theorem Good.enc {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {l : Lab G}
    {d : Gift G} (hd : d ∈ s.gifts) (hl : label s d = some l) (hnew : bk.again l d = none) {x : Dig}
    (hx : B (.inr (.inl l)) = some x) (m : Key × Key) :
    Good s { bk with made := bk.made ++ [(l, d, G.W.kem.enc (G.W.kem.gen x).1 m.1)] }
      (update A (.inl (coinCell d)) (some m.1)) (update B (.inr (.inr (l, d))) (some m)) := by
  have notmade : ∀ e ∈ bk.made, ¬ (e.1 = l ∧ e.2.1 = d) := fun e he h => by
    unfold Lasting.Book.again at hnew
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hnew
    exact hnew e he (by simpa using h)
  have mv : Moved s (coinCell d) := .inr ⟨d, hd, rfl⟩
  refine ⟨g.keys, fun z hz => ?_, fun l' hl' => ?_, fun d' hd' => ?_, fun l' hl' => ?_, fun l' d' hn => ?_, fun e he => ?_,
    ?_, fun z gid e hf hm => ?_, g.pairs, g.gifts, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj⟩
  · rw [update_of_ne (show (Sum.inl z : Z3 T) ≠ Sum.inl (coinCell d) from fun e => hz (by cases e; exact mv)),
      update_of_ne (by simp)]; exact g.same z hz
  · rw [update_of_ne (by simpa using (coin_ne_kem d l').symm), update_of_ne (by simp)]; exact g.seed l' hl'
  · obtain ⟨l', e, h⟩ := g.coin d' hd'
    by_cases ed : d' = d
    · subst ed; rw [hl] at e; cases e
      exact ⟨l, hl, by simp only [update_self]; rfl⟩
    · refine ⟨l', e, ?_⟩
      rw [update_of_ne (by simpa using fun e' => ed (coinCell_inj e')), update_of_ne (by simpa using fun _ => ed)]; exact h
  · rw [update_of_ne (by simp)]; exact g.seedNone l' hl'
  · by_cases e : (l', d') = (l, d)
    · cases e; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
    · rw [update_of_ne (by simpa using e)] at hn
      obtain ⟨e', he', h1, h2⟩ := g.coinMade l' d' hn
      exact ⟨e', List.mem_append_left _ he', h1, h2⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2, x', m', h3, h4, h5⟩ := g.made e he
      refine ⟨h1, h2, x', m', by rw [update_of_ne (by simp)]; exact h3, ?_, h5⟩
      rw [update_of_ne (by simpa using fun a b => notmade e he ⟨a, b⟩)]; exact h4
    · rw [List.mem_singleton] at he; subst he
      exact ⟨hd, hl, x, m, by rw [update_of_ne (by simp)]; exact hx, by simp, rfl⟩
  · show ((bk.made ++ [(l, d, G.W.kem.enc (G.W.kem.gen x).1 m.1)]).map fun e => (e.1, e.2.1)).Nodup
    rw [List.map_append]
    refine List.Nodup.append g.nodup (List.nodup_singleton _) ?_
    simp only [List.map_cons, List.map_nil, List.disjoint_singleton, List.mem_map, not_exists, not_and]
    intro e he h; exact notmade e he ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rw [update_of_ne (by simp)]; exact g.fresh z gid e hf hm
  · obtain ⟨h1, x', h2, h3⟩ := g.shown y hy
    exact ⟨h1, x', by rw [update_of_ne (by simp)]; exact h2, h3⟩
end Rime.Estimates.Repair.Moves.Kem
