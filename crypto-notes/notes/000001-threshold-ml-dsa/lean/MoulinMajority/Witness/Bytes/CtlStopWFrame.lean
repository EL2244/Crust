import MoulinMajority.Witness.Bytes.CtlStopWAtk
import MoulinMajority.Witness.Bytes.RunKeyLateSeat
import MoulinMajority.Witness.Bytes.RunLayer
open Common.Hop MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (kit)

section frame
variable {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {γ : Type}
def SwGoes (Lv : ℕ) (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z) (l₀ : Seen (flagOr kit Lv).V) (σ : (whole kit Lv).σ)
    (P : Prog (Call KG) Reply γ) (Q : γ → Hosts KG → (game kit Lv).σ → Prop) : Prop :=
  ∃ (df : Hosts KG) (zf : (game kit Lv).σ) (l'' : Seen (flagOr kit Lv).V) (a : γ), Tabled g l₀ l'' ∧ Q a df zf ∧
    Goes (whole kit Lv) g σ P a ((df, zf), l'')
theorem sws_step {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) {x : Call KG} {d d' : Hosts KG}
    {z z' : (game kit Lv).σ} {r : Reply x} (w : Walk kit Lv g (Approvals.answer kit x d) z (r, d') z')
    {f : Reply x → Prog (Call KG) Reply γ} {Q : γ → Hosts KG → (game kit Lv).σ → Prop}
    (hc : ∀ l', Tabled g l₀ l' → SwGoes Lv g l₀ ((d', z'), l') (f r) Q) :
    SwGoes Lv g l₀ ((d, z), l) (.ask x f) Q := by
  obtain ⟨l', st, t'⟩ := wk_walk kit w l
  obtain ⟨df, zf, l'', a, t'', q, h⟩ := hc l' (tabled_trans t t')
  exact ⟨df, zf, l'', a, t'', q, goes_ask st h⟩
theorem sws_ret {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) (d : Hosts KG) (z : (game kit Lv).σ) (b : γ)
    {Q : γ → Hosts KG → (game kit Lv).σ → Prop} (q : Q b d z) : SwGoes Lv g l₀ ((d, z), l) (.ret b) Q :=
  ⟨d, z, l, b, t, q, goes_ret _ _⟩
end frame

section steps
variable {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {γ β : Type} {l₀ : Seen (flagOr kit Lv).V}
  {σ : (whole kit Lv).σ} (rule refuse : Bool)
theorem sws_q {Q : γ → Hosts KG → (game kit Lv).σ → Prop} {F : CoordinatorProg KG β → Log KG → Prog (Call KG) Reply γ}
    {q : Question KG} {f : ByteBlame.CorruptReply KG → CoordinatorProg KG β} {s : Log KG}
    (h : SwGoes Lv g l₀ σ (F (.ask (.inr (some q)) f) s) Q) :
    SwGoes Lv g l₀ σ (upToC kit rule F (.ask (.inr (some q)) f) s) Q := h
theorem sws_word {w : OperatorCall KG} {k : Reply (.inl w) → Prog (Play KG) Play.Reply γ} {H : CoordinatorProg KG (β × List ℕ)}
    {s : Log KG} {Q : γ × Option β × Bool → Hosts KG → (game kit Lv).σ → Prop}
    (h : SwGoes Lv g l₀ σ (.ask (.inl w) fun y => meetC kit rule refuse (k y) H (s.after kit (.inl w) y)) Q) :
    SwGoes Lv g l₀ σ (meetC kit rule refuse (.ask (.inl (.inl w)) k) H s) Q := h
theorem sws_pass {x : ByteMove KG} {k : Reply (.inr x) → Prog (Play KG) Play.Reply γ} {H : CoordinatorProg KG (β × List ℕ)}
    {s : Log KG} {Q : γ × Option β × Bool → Hosts KG → (game kit Lv).σ → Prop}
    (h : SwGoes Lv g l₀ σ (.ask (.inr x) fun y => meetC kit rule false (k y) H (s.after kit (.inr x) y)) Q) :
    SwGoes Lv g l₀ σ (meetC kit rule false (.ask (.inl (.inr x)) k) H s) Q := by
  rw [sw_meet_pass]; exact h
theorem sws_refused {c : ℕ} {a b : Bytes} {k : Reply (.inr (.reply c a b) : Call KG) → Prog (Play KG) Play.Reply γ}
    {H : CoordinatorProg KG (β × List ℕ)} {s : Log KG} {Q : γ × Option β × Bool → Hosts KG → (game kit Lv).σ → Prop}
    (hc : c ∈ links H) (h : SwGoes Lv g l₀ σ (meetC kit rule true (k none) H s) Q) :
    SwGoes Lv g l₀ σ (meetC kit rule true (.ask (.inl (.inr (.reply c a b))) k) H s) Q := by
  rw [sw_meet_refused kit rule c a b k H s hc]; exact h
theorem sws_act {a' : ByteBlame.CorruptReply KG} {k : Option (Question KG) → Prog (Play KG) Play.Reply γ} {q : Question KG}
    {f : ByteBlame.CorruptReply KG → CoordinatorProg KG (β × List ℕ)} {s : Log KG} {Q : γ × Option β × Bool → Hosts KG → (game kit Lv).σ → Prop}
    (h : SwGoes Lv g l₀ σ (upToC kit rule (fun h s => meetC kit rule refuse (k (asked h)) h s)
      (f { a' with mute := a'.mute ∪ s.cut }) { s with cut := ∅ }) Q) :
    SwGoes Lv g l₀ σ (meetC kit rule refuse (.ask (.inr a') k) (.ask (.inr (some q)) f) s) Q := h
theorem sws_ite_p {α δ : Type} {c : Prop} [Decidable c] {A B : ByteBlame.Coordinator KG δ} {m : ByteBlame.CoordRuns KG}
    {gg : δ × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (Question KG)) (Two ByteMove.Reply (Asks KG)) α}
    {F : CoordinatorProg KG β → Log KG → Prog (Call KG) Reply γ} {M : α → β} {s : Log KG}
    {Q : γ → Hosts KG → (game kit Lv).σ → Prop}
    (hc : ¬ c) (k' : SwGoes Lv g l₀ σ (upToC kit rule F (M <$> (B m).bind gg) s) Q) :
    SwGoes Lv g l₀ σ (upToC kit rule F (M <$> ((if c then A else B) m).bind gg) s) Q := by
  rw [if_neg hc]; exact k'
theorem sws_ite_t {α δ : Type} {c : Prop} [Decidable c] {A B : ByteBlame.Coordinator KG δ} {m : ByteBlame.CoordRuns KG}
    {gg : δ × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (Question KG)) (Two ByteMove.Reply (Asks KG)) α}
    {F : CoordinatorProg KG β → Log KG → Prog (Call KG) Reply γ} {M : α → β} {s : Log KG}
    {Q : γ → Hosts KG → (game kit Lv).σ → Prop}
    (hc : c) (k' : SwGoes Lv g l₀ σ (upToC kit rule F (M <$> (A m).bind gg) s) Q) :
    SwGoes Lv g l₀ σ (upToC kit rule F (M <$> ((if c then A else B) m).bind gg) s) Q := by
  rw [if_pos hc]; exact k'
end steps
end MoulinMajority.OnBytes.Witness
