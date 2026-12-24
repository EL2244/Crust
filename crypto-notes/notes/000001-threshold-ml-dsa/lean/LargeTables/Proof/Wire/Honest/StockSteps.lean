import LargeTables.Proof.Wire.Fixed
import LargeTables.Proof.Wire.Honest.StockKnows
import LargeTables.Proof.Wire.Honest.Messages
import Common.LowBits.Proof.Prog

/-! # Honest runs on messages: the calls of the stock, one by one -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open Common.LowBits (fixed_map fixed_bind fixed_sample fixed_pure)
open MoulinTables (Name Item Sums Plus KeyTest)
variable {p : Profile} {R : Rings p} {α β : Type}

/-- If w holds, some value in the support meets P. If not, all do. -/
def Reach (w : Prop) (μ : PMF α) (P : α → Prop) : Prop := (¬ w → ∀ r ∈ μ.support, P r) ∧ (w → ∃ r ∈ μ.support, P r)
variable {w : Prop}
theorem Reach.pure {a : α} {P : α → Prop} (h : P a) : Reach w (PMF.pure a) P :=
  ⟨fun _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h, fun _ => ⟨a, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩⟩
theorem Reach.bind {μ : PMF α} {f : α → PMF β} {M : α → Prop} {P : β → Prop} (h : Reach w μ M) (h' : ∀ a, M a → Reach w (f a) P) : Reach w (μ.bind f) P :=
  ⟨fun n r hr => by obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (h' a (h.1 n a ha)).1 n r hr, fun y => by
    obtain ⟨a, ha, m⟩ := h.2 y; obtain ⟨r, hr, e⟩ := (h' a m).2 y; exact ⟨r, (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hr⟩, e⟩⟩
theorem Reach.map {μ : PMF α} {f : α → β} {P : β → Prop} (h : Reach w μ fun a => P (f a)) : Reach w (μ.map f) P := h.bind fun _ => .pure
theorem Reach.mono {μ : PMF α} {P P' : α → Prop} (h : Reach w μ P) (i : ∀ a, P a → P' a) : Reach w μ P' :=
  ⟨fun n r hr => i _ (h.1 n r hr), fun y => (h.2 y).imp fun _ x => ⟨x.1, i _ x.2⟩⟩
theorem Reach.of {μ : PMF α} {P P' : α → Prop} (h : ∀ r ∈ μ.support, P r) (h' : w → ∃ r ∈ μ.support, P' r) : Reach w μ fun r => P r ∧ (w → P' r) :=
  ⟨fun n r hr => ⟨h r hr, fun y => absurd y n⟩, fun y => (h' y).imp fun r x => ⟨x.1, h r x.1, fun _ => x.2⟩⟩
section Loops
variable {σ X ι : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {s : σ}
theorem Reach.seq {m : Prog X Y α} {f : α → Prog X Y β} {M P} (a : Reach w (lawWith h m s) M) (b : ∀ r, M r → Reach w (lawWith h (f r.1) r.2) P) :
    Reach w (lawWith h (m >>= f) s) P := by rw [lawWith_seq]; exact a.bind b
theorem Reach.mapM {f : ι → Prog X Y α} {Inv : List ι → List α → σ → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o t, done ++ l = d ++ j :: rest → Inv d o t → Reach w (lawWith h (f j) t) fun r => Inv (d ++ [j]) (o ++ [r.1]) r.2)
    (i : Inv done out s) : Reach w (lawWith h (l.mapM f) s) fun r => Inv (done ++ l) (out ++ r.1) r.2 := by
  induction l generalizing done out s with
  | nil => rw [List.mapM_nil]; exact .pure (by simpa using i)
  | cons j l ih =>
    rw [List.mapM_cons]
    refine (step done j l out s rfl i).seq fun r i => ?_
    exact (ih (done ++ [j]) (out ++ [r.1]) (fun d j' rest o t e => step d j' rest o t (by simpa using e)) i).seq fun u i => .pure (by simpa using i)
theorem Reach.forM {f : ι → Prog X Y Unit} {Inv : List ι → σ → Prop} (l done : List ι)
    (step : ∀ d j rest t, done ++ l = d ++ j :: rest → Inv d t → Reach w (lawWith h (f j) t) fun r => Inv (d ++ [j]) r.2)
    (i : Inv done s) : Reach w (lawWith h (l.forM f) s) fun r => Inv (done ++ l) r.2 := by
  induction l generalizing done s with
  | nil => exact .pure (by simpa using i)
  | cons j l ih =>
    refine (step done j l s rfl i).seq fun r i => ?_
    simpa using ih (done ++ [j]) (fun d j' rest t e => step d j' rest t (by simpa using e)) i
end Loops

variable {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R} {e : Name → Vec 5 Fq} {T : Tally R} {s : Stock R}
theorem law_play (x : Turn R) : lawWith (below H g C Q C' key) (play x) s = fixed (oracles H g) (turn C Q C' (exactNoise p.dev · 0) key x s) := lawWith_call ..
theorem law_ask (x : Call p) : lawWith (host H g C Q C' key named e) (ask x) (T, s) =
    (lawWith (below H g C Q C' key) (clerk C named e (.inr x) T) s).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
/-- The call of the vault that draws an item. -/
def drawing : Item → Ask p | .attempt a => .nonce a | .kit κ => .kit κ | .coin n => .coin n
theorem law_make {k : Public} (y : Item) (hk : s.desk.book.key = some k) (new : y ∉ s.desk.book.made) :
    fixed (oracles H g) (turn C Q C' (exactNoise p.dev · 0) key (.make y) s) = (Vault.answer key (drawing y) s.vault).map fun z =>
      ((), { s with desk := { s.desk with book := { s.desk.book with made := insert y s.desk.book.made } }, vault := z.2 }) := by
  cases y <;> simp only [turn, Stock.asks, making, Book.step, hk, Book.act, if_neg new, vault, serve_map, serve_call, fixed_map, fixed_sample, PMF.map_comp] <;> rfl
theorem law_key (h : KeyTest key.2) : lawWith (host H g C Q C' key named e) (ask .key) ({}, {}) = PMF.pure (some key.pub, {},
    { shared := True, desk := { book := { key := some key.pub, keyed := True }, mine := fun j => { key := keyPoints C' key.2 (fun _ => {}) j } } }) := by
  rw [law_ask, clerk, lawWith_seq, law_play]
  simp only [turn, Stock.asks, Book.step, if_false, vault, serve_map, serve_call, fixed_map, fixed_sample, Vault.answer, if_pos h]
  erw [PMF.pure_map, PMF.pure_map, PMF.pure_bind, lawWith_seq, law_play]
  simp only [turn, fixed_pure, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rw [if_pos ⟨by simp, not_false⟩]
theorem still_hold {B : Book p} {k : Public} (hk : B.key = some k) {j : p.Party} {y : Item} (h : j ∉ C ∧ y ∈ B.made ∧ B.mark j y = none) :
    still C Q B (.hold j y) = B.setMarks j (update (B.mark j) y (some (Signer.Honest.firstMark y))) := by
  simp only [still, Book.step, hk, Book.act, if_pos h]; cases y <;> rfl
theorem law_hold {j : p.Party} {y : Item} (hy : (named y).item = y) (hr : (named y).Right) (h : Passing C s.desk.book s.shared j (named y)) :
    lawWith (host H g C Q C' key named e) (ask (.hold j y)) (T, s) = (unif (Named.Drawn R)).map fun d =>
      let u := (s.wires y).getD ((named y).learn C' key.2 s.vault d)
      ((), T, { s with
        wires := update s.wires y (some u)
        desk := { s.desk with book := still C Q s.desk.book (.hold j y), mine := update s.desk.mine j (u j (s.desk.mine j)) } }) := by
  rw [law_ask, clerk, lawWith_map, law_play]
  simp only [turn, Named.fixed_same hr, hy, if_pos h, fixed_bind, fixed_sample, fixed_pure]
  rw [PMF.map_bind, PMF.map_bind]; simp only [PMF.pure_map]; rfl
theorem law_take {j : p.Party} {a : Name} {x : Moulin.Digits} {k : Public} (hk : s.desk.book.key = some k) (h : (j, a) ∈ s.desk.committed)
    (h' : s.desk.book.mark j (.attempt a) = some .waits ∧ a ∈ s.desk.book.committed) :
    lawWith (host H g C Q C' key named e) (ask (.take j a x)) (T, s) = PMF.pure ((), T, { s with desk := { s.desk with book :=
      { s.desk.book.setMarks j (update (s.desk.book.mark j) (.attempt a) (some .free)) with
        took := update s.desk.book.took j (update (s.desk.book.took j) a x) } } }) := by
  rw [law_ask, clerk, lawWith_map, law_play]
  simp only [turn, Desk.move, if_pos h, still, Book.step, hk, Book.act, if_pos h', fixed_map, fixed_pure, PMF.pure_map]
  rfl
theorem law_commit {j : p.Party} {a : Name} (h : s.desk.Waits Q j a) :
    lawWith (below H g C Q C' key) (play (.move (.commit j a))) s = (exactNoise p.dev ((s.desk.mine j).shares j a) 0).map fun y =>
      (some ⟨.commit a, msgOf g C (s.desk.mine j) j [] s.desk.matrix y (.commit a)⟩, { s with desk := s.desk.commits j a }) := by
  rw [law_play]
  simp only [turn, Desk.move, if_pos h, fixed_map, fixed_bind, fixed_sample, send_fixed, PMF.pure_map]
  rw [PMF.map_bind]; simp only [PMF.pure_map]; rfl

end LargeTables.Wire.Calm
