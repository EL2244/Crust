import RobustTools.Proof.AccountsPlan
import RobustTools.Proof.Keys
/-! What a true message meets, and the points of masks. -/
noncomputable section
namespace RobustTools.Proof.Account
open Finset Function Classical Common Checks Accounting
open scoped ENNReal

section Messages
variable {G : Checks} {S : G.Statement} {Q Dg σ : Type} {R : Q → Type} {hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)}
  {g : (x : Q) → σ → PMF (R x × σ)} {h : G.Hand}

/-- Each part is that of an honest prover. -/
def Honest (S : G.Statement) (h : G.Hand) (t : G.Talk) : Prop := ∀ n (hn : n < t.length), t[n].1 = part S (t.take n) h

theorem Honest.snoc {t : G.Talk} (k : Honest S h t) (a : G.Coins) : Honest S h (t ++ [(part S t h, a)]) := fun n hn => by
  by_cases c : n < t.length
  · rw [List.getElem_append_left c, List.take_append_of_le_length c.le]
    exact k n c
  · obtain rfl : n = t.length := by simp at hn; omega
    simp

theorem talk_honest (n : ℕ) {d : Dg} {t₀ t : G.Talk} {s : σ} {r : Option G.Talk × σ} (k : Honest S h t₀)
    (hr : r ∈ (lawWith g (talk S hash (fun t => pure (part S t h)) n d t₀) s).support) (e : r.1 = some t) :
    t.length = t₀.length + n ∧ Honest S h t := by
  induction n generalizing d t₀ s with
  | zero =>
    obtain rfl := mem_lawWith_pure.1 hr
    obtain rfl := Option.some.inj e
    exact ⟨rfl, k⟩
  | succ n ih =>
    rw [talk, pure_bind] at hr
    obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
    split_ifs at hr
    · obtain rfl := mem_lawWith_pure.1 hr
      cases e
    · obtain ⟨l, k'⟩ := ih (k.snoc a.1.2) hr
      exact ⟨by rw [l, List.length_append, List.length_singleton]; omega, k'⟩

/-- A message of an honest prover is whole and true, on rows that are zero. -/
theorem prove_honest {d : Dg} {t : G.Talk} {s : σ} {r : Option G.Talk × σ} (hr : r ∈ (lawWith g (Checks.prove S hash h d) s).support)
    (e : r.1 = some t) : t.length = depth S + 2 ∧ Honest S h t ∧ Sound S h (part S [] h) := by
  unfold Checks.prove at hr
  split_ifs at hr with ok
  · obtain ⟨l, k⟩ := talk_honest _ (fun _ hn => absurd hn (by simp)) hr e
    exact ⟨by simpa using l, k, ok⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    cases e
end Messages

variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f}

omit [Fintype H] in
theorem veils_ok (ok : G.Fine) : G.veils.Ok := ⟨ok.2.1, fun c l => by
  have := ((ok.2.2 c).1 l).map (G.emb c)
  rwa [map_sub, (ok.2.2 c).2] at this⟩

/-- A corrupt holder reads no hidden mask. -/
theorem masked_corrupt (ok : G.Fine) (w : G.Masks) (j st S) {l : H} (hl : l ∈ G.corrupt) (h : G.Hand) : masked w j st S l h = h := by
  have z : ∀ U ∈ G.hidden, l ∈ U.1 := fun U hU => ok.2.1.1.2.1 U hU hl
  funext c
  refine Prod.ext rfl (funext fun a => ?_)
  cases a <;> simp [masked, point_only_zero _ _ z]

/-- Hands with the hidden masks fit degree `f` too. -/
theorem masked_fit (ok : G.Fine) (w : G.Masks) (j st S) {h : H → G.Hand} {c : G.Rg} (k : Fit (G.pts c) (G.forms c) Set.univ f (h · c)) :
    Fit (G.pts c) (G.forms c) Set.univ f fun l => masked w j st S l (h l) c := by
  refine ⟨k.1, fun a => (k.2 a).add ?_⟩
  cases a with
  | input i =>
    dsimp only
    split_ifs
    · exact .of_shares ((shares_point_at (G.ptsP c) (G.slot c) 0 Set.univ _).map_add (π' := G.pts c) (a' := 0) (G.emb c).toAddMonoidHom
        (fun l z => by simp [(ok.2.2 c).2]) fun z => by simp)
    · exact lies_point ..
    · exact .const ..
  | level n m =>
    dsimp only
    split_ifs
    · exact lies_point ..
    · exact .const ..
  | last => exact lies_point ..

end RobustTools.Proof.Account
