import Rime.Estimates.Repair.Proof.MoveKemCheck
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
theorem addPair_some {l pl : List (Lab G)} {x : Lab G} (h : addPair l x = some pl) :
    pl = (if x ∈ l then l else l ++ [x]) ∧ (x ∉ l → l.length < M.keys) := by
  unfold addPair within at h; split_ifs at h with h1 h2 <;> simp_all
omit M in
theorem label_cons {s s' : Over G} {d : Gift G} {l : Lab G} {y : Dig × Party G × G.W.kem.EK × ℕ} (hs : s'.shown = y :: s.shown)
    (h : label s d = some l) : label s' d = some l := by
  unfold label at h ⊢
  obtain ⟨y', hy, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [hs, List.reverse_cons, List.find?_append, hy]; rfl
omit M in
theorem kemCell_inj {l l' : Lab G} (h : kemCell l = kemCell l') : l = l' := by
  obtain ⟨k, gid, q⟩ := l; obtain ⟨k', gid', q'⟩ := l'
  simp only [kemCell, Spot.mend.injEq, Sum.inr.injEq, Mend.kem.injEq] at h
  obtain ⟨rfl, rfl, e⟩ := h
  have : q = q' := Fin.ext (by unfold number at e; omega)
  subst this; rfl
omit M in
theorem coin_ne_kem (d : Gift G) (l : Lab G) : coinCell d ≠ kemCell l := by
  simp [coinCell, kemCell]
omit M in
theorem law_seed (l : Lab G) : (law5 (T := T) (.inr (.inl l))).map (fun v : Dig => v) = law3 (T := T) (.inl (kemCell l)) := by
  show (unif Dig).map (fun v => v) = unif Dig
  exact PMF.map_id _
theorem Good.pair {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {l₀ : Lab G}
    {pl : List (Lab G)} (hp : addPair s.pairs l₀ = some pl) (hn : l₀.2.1 ∈ s.near.map (·.1)) (hq : Honest l₀.2.2) (v : Dig)
    (hv : B (.inr (.inl l₀)) = none ∨ B (.inr (.inl l₀)) = some v) :
    Good { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } (bk.add l₀)
      (update A (.inl (kemCell l₀)) (some v)) (update B (.inr (.inl l₀)) (some v)) := by
  obtain ⟨epl, _⟩ := addPair_some hp
  have mem : ∀ l, l ∈ pl ↔ l ∈ s.pairs ∨ l = l₀ := fun l => by
    rw [epl]; split_ifs with h
    · exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
    · simp
  have ml : ∀ z, Moved s z → Moved { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } z :=
    fun z h => h.elim (fun ⟨l, hl, e⟩ => .inl ⟨l, (mem l).2 (.inl hl), e⟩) .inr
  have m0 : Moved { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } (kemCell l₀) :=
    .inl ⟨l₀, (mem l₀).2 (.inr rfl), rfl⟩
  have seedv : ∀ x, B (.inr (.inl l₀)) = some x → x = v := fun x h => by
    rcases hv with h' | h' <;> rw [h'] at h <;> simp_all
  refine ⟨?_, fun z hz => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn' => ?_, fun e he => ?_, g.nodup,
    fun z gid e hf hm => ?_, fun l hl => ?_, fun d hd => ?_, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj⟩
  · show (Lasting.Book.add bk l₀).keys = pl
    unfold Lasting.Book.add; dsimp only; rw [g.keys, epl]
    by_cases h : l₀ ∈ s.pairs <;> simp [h]
  · have ne : z ≠ kemCell l₀ := fun e => hz (e ▸ m0)
    rw [update_of_ne (by simpa using ne), update_of_ne (by simp)]
    exact g.same z fun h => hz (ml z h)
  · by_cases e : l = l₀
    · subst e; simp only [update_self]; rfl
    · rw [update_of_ne (by simpa using fun h => e (kemCell_inj h)), update_of_ne (by simpa using e)]
      exact g.seed l (((mem l).1 hl).resolve_right e)
  · obtain ⟨l, e, h⟩ := g.coin d hd
    refine ⟨l, label_cons rfl e, ?_⟩
    rw [update_of_ne (by simpa using coin_ne_kem d l₀), update_of_ne (by simp)]; exact h
  · have h1 : l ∉ s.pairs := fun h => hl ((mem l).2 (.inl h))
    have h2 : l ≠ l₀ := fun h => hl ((mem l).2 (.inr h))
    rw [update_of_ne (by simpa using h2)]; exact g.seedNone l h1
  · rw [update_of_ne (by simp)] at hn'; exact g.coinMade l d hn'
  · obtain ⟨h1, h2, x, m, h3, h4, h5⟩ := g.made e he
    refine ⟨h1, label_cons rfl h2, x, m, ?_, by rw [update_of_ne (by simp)]; exact h4, h5⟩
    by_cases el : e.1 = l₀
    · rw [el] at h3 ⊢; rw [update_self, seedv x h3]
    · rw [update_of_ne (by simpa using el)]; exact h3
  · rw [update_of_ne (by simp)]; exact g.fresh z gid e hf fun h => hm (ml z h)
  · rcases (mem l).1 hl with h | h
    · exact g.pairs l h
    · subst h; exact ⟨hn, hq⟩
  · obtain ⟨h1, h2, h3, h4⟩ := g.gifts d hd
    obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 h4
    exact ⟨h1, h2, h3, by rw [label_cons rfl e]; simp⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨(mem _).2 (.inr rfl), v, by simp, rfl⟩
    · obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
      refine ⟨(mem _).2 (.inl h1), x, ?_, h3⟩
      by_cases el : (y.2.2.2, y.1, y.2.1) = l₀
      · rw [el] at h2 ⊢; rw [update_self, seedv x h2]
      · rw [update_of_ne (by simpa using el)]; exact h2
omit M in
theorem pairOf_serve (k : ℕ) (gid : Dig) (q : Party G) (f : G.W.kem.EK × G.W.kem.DK → β) (t₁ : Still.State T) :
    (f <$> pairOf k gid q : Mid T β).serve down t₁ =
      (call (Sum.inl (kemCell (k, gid, q))) : Prog (Z3 T) (V3 T) Dig) >>= fun v => pure (f (G.W.kem.gen v), t₁) := rfl
theorem downL_key (real : Bool) (l : Lab G) (t₁ : Still.State T) (b : Bk G × Unit) (h : l ∈ b.1.keys ∨ b.1.keys.length < M.keys) :
    downL real c (.inl (.inl (.key l))) (t₁, b) =
      (fun v => (some (G.W.kem.gen v).1, t₁, (b.1.add l, ()))) <$> (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) := by
  obtain ⟨bk, ⟨⟩⟩ := b
  rw [downL_last]
  unfold lastHost lastingG lasting
  simp only [Lasting.serve]
  rw [if_pos h]; rfl
theorem key_serve (l : Lab G) (t₁ : Still.State T) (b : Bk G × Unit) (K : Option G.W.kem.EK → Top T β)
    (h : l ∈ b.1.keys ∨ b.1.keys.length < M.keys) :
    (kem (.key l) >>= K).serve (downL true c) (t₁, b) = (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) >>=
      fun v => (K (some (G.W.kem.gen v).1)).serve (downL true c) (t₁, (b.1.add l, ())) := by
  rw [Keygen.serve_bind']; unfold kem
  rw [serve_call, downL_key c true l t₁ b h, bind_map_left]
theorem couple_publish (k : ℕ) (r : RecoveryData G) (q : Party G) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T))
    (B : Tab (V5 T)) (hl : s.lost = false) (g : Good s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) :
    Couple c (.publish k r q) ((s, t), A) (((s, t), b), B) := by
  refine couple_special c t b A B hl ?_
  show LC law3 law5 ((if _ then _ else _ : Mid T _).serve down t) A ((if _ then _ else _ : Top T _).serve (downL true c) (t, b)) B Post
  split_ifs with hk
  · refine couple_checked c r none _ _ t b A B g ag fun gid pub t₁ A₁ B₁ hfar g₁ ag₁ => ?_
    cases hp : addPair (s.pairs) (k, gid, q) with
    | none => simp only [Option.elim]; exact .pure ⟨rfl, rfl, ag₁, fun _ => g₁⟩
    | some pl =>
      simp only [Option.elim]
      have hq : Honest q := hk.2
      obtain ⟨epl, room⟩ := addPair_some hp
      have hroom : (k, gid, q) ∈ b.1.keys ∨ b.1.keys.length < M.keys := by
        rw [g₁.keys]; by_cases h : (k, gid, q) ∈ s.pairs
        · exact .inl h
        · exact .inr (room h)
      have hn : gid ∈ ({ s with near := (gid, pub) :: s.near } : Over G).near.map (·.1) := by simp
      have hAB : A₁ (.inl (kemCell (k, gid, q))) = B₁ (.inr (.inl (k, gid, q))) := by
        by_cases h : (k, gid, q) ∈ s.pairs
        · exact g₁.seed _ h
        · have nm : ¬ Moved ({ s with near := (gid, pub) :: s.near } : Over G) (kemCell (k, gid, q)) := by
            rintro (⟨l, hl, e⟩ | ⟨d, _, e⟩)
            · exact h (kemCell_inj e ▸ hl)
            · exact coin_ne_kem d _ e.symm
          rw [g₁.same _ nm, g₁.fresh _ gid (shaped_kem hq) hfar nm, g₁.seedNone _ h]; rfl
      rw [pairOf_serve, key_serve c _ _ _ _ hroom]
      refine LC.bind (I := fun v A₂ v' B₂ => v = v' ∧ A₂ = update A₁ (.inl (kemCell (k, gid, q))) (some v) ∧
          B₂ = update B₁ (.inr (.inl (k, gid, q))) (some v) ∧
          (B₁ (.inr (.inl (k, gid, q))) = none ∨ B₁ (.inr (.inl (k, gid, q))) = some v)) ?_
        fun v A₂ v' B₂ ⟨e1, e2, e3, e4⟩ => ?_
      · cases e : B₁ (.inr (.inl (k, gid, q))) with
        | some v => exact LC.set (hAB.trans e) e ⟨rfl, (update_eq_self_iff.2 (hAB.trans e).symm).symm,
            (update_eq_self_iff.2 e.symm).symm, .inr rfl⟩
        | none =>
          exact LC.fresh (z := (Sum.inl (kemCell (k, gid, q)) : Z3 T)) (z' := (Sum.inr (Sum.inl (k, gid, q)) : Z5 T)) (f := fun v : Dig => v)
            (hAB.trans e) e (by exact law_seed (k, gid, q)) fun v => ⟨rfl, by convert rfl, by convert rfl, .inl rfl⟩
      · subst e1 e2 e3
        refine .pure ⟨rfl, rfl, fun o => ?_, fun _ => g₁.pair hp hn hq v e4⟩
        rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag₁ o
  · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
