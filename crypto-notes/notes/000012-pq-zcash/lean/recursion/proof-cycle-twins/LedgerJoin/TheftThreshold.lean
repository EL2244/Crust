import LedgerJoin.LightTwinLedger
/-! The theft event in the threshold form: count the places that displayed the spend as lost. -/
open Classical PrunedLedger PrunedLedger.M PrunedLedger.LedgerResults
namespace LazyTwins.StampFree
variable {T : Ty} {Ξ Γ : Type} {Tb : Table} {H : Hash Nat} {Sc : Scheme Nat} {Tk : Tokens} {dc : Nat} {r : M.Row}
  {rt : T.Root → Nat} {stp : List (Row T) → Row T → Ξ → Option Step} {tc : List (Row T) → Ξ → List Call} {S : Sys T}
  {G : (T.C → Option T.V) → List (Row T) → Ξ → Prop} [Fintype T.V] {acc ev sz} {X : Sys.L T → Ξ} {Q κ}
/-- the run R displayed the spend of o's note in x, at its true value if the note was mined -/
def Shows (H : Hash Nat) (ch : Chain) (o : OwnNamed) (x : Form) (R : Press) : Prop := R.avk = o.2.1.avk H ∧ R.eff = x.eff ∧
  ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf ch (o.1.cm H) → v = o.1.v)
theorem theft_threshold (Y : S.TwinX acc ev sz X G Q κ) (A : Steps Tb H Sc Tk dc r rt stp tc S G) (hT : Tb.Ok) (fl : Γ → Files T)
    {P : Sys.P T Γ} {D0} (K : S.Keys D0) (fr : Free ev D0) (hb : Sys.UptoX sz ev P D0 Q) (hl : ∀ r ∈ Tb.rows, 1 ≤ r.lam)
    (runs : Γ → List Press) (lost : Γ → M.Row → Nat × Nat → Prop) (o : Γ → OwnNamed) (f : Γ → Nat) :
    prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ (∀ R ∈ runs γ, R.Ok Tb H) ∧
      (o γ).1.Of H ((o γ).2.1.avk H) (o γ).2.2 ∧ ∃ x ∈ forms (fl γ).ch, (o γ).1.nf H (f γ) ∈ x.2.shows ∧
      ¬ (o γ).2.1.Has (max 1 (o γ).2.1.thr) fun _ k => lost γ (Tb.row x.1) k ∨ ∃ R ∈ runs γ,
        (Tb.row x.1).file.reads R.key = (Tb.row x.1).file.reads k ∧ Shows H (fl γ).ch (o γ) x.2 R) ≤
      κ + prr P D0 (fun γ E => ∃ b, finder H (tcs tc S X Q (fl γ) E ++ ((rd stp S X Q (fl γ) E).all Tb H dc ++
        (runs γ).flatMap (·.calls Tb H) ++ [o γ].flatMap (·.calls H [f γ]))) = some b ∧ PrunedLedger.Break H b) +
      prr P D0 fun γ E => let d := rd stp S X Q (fl γ) E; ∃ s ∈ d.st,
        ¬ Unforged Tb H Sc Tk (d.calls Tb H dc) (Tb.row s.h).file s.ds (runs γ) (lost γ (Tb.row s.h)) (o γ).2.1 := by
  have := any Y A fl K fr hb (fun γ d => (∀ R ∈ runs γ, R.Ok Tb H) → (o γ).1.Of H ((o γ).2.1.avk H) (o γ).2.2 →
      (∀ s ∈ d.st, Unforged Tb H Sc Tk (d.calls Tb H dc) (Tb.row s.h).file s.ds (runs γ) (lost γ (Tb.row s.h)) (o γ).2.1) →
      ∀ x ∈ forms d.ch, (o γ).1.nf H (f γ) ∈ x.2.shows → (o γ).2.1.Has (max 1 (o γ).2.1.thr) fun _ k => lost γ (Tb.row x.1) k ∨
        ∃ R ∈ runs γ, (Tb.row x.1).file.reads R.key = (Tb.row x.1).file.reads k ∧ Shows H d.ch (o γ) x.2 R)
    (fun γ d => d.all Tb H dc ++ (runs γ).flatMap (·.calls Tb H) ++ [o γ].flatMap (·.calls H [f γ]))
    (fun _ _ _ m => by simp [DChain.all, m]) fun γ d => upTo_iff.2 fun C k u w g x m n => by_contra fun c => by
      obtain ⟨R, a, b⟩ := upTo_iff.1 (derived_own_nf_shown hT H Sc Tk dc hl d ((runs γ).filter fun R => ¬ Shows H d.ch (o γ) x.2 R)
        (fun ρ k => lost γ ρ k ∨ ∃ R ∈ runs γ, ρ.file.reads R.key = ρ.file.reads k ∧ Shows H d.ch (o γ) x.2 R) (o γ) (f γ))
        (C.mono fun y z => by
          simp only [List.mem_append, List.mem_flatMap, List.mem_filter] at z ⊢
          exact z.imp_left (.imp_right fun ⟨R, a, b⟩ => ⟨R, a.1, b⟩))
        ⟨k, fun R a => u R (List.mem_of_mem_filter a), by simpa using w⟩ x m n ⟨c, fun s i e t j l q => by
          have y := e ▸ g s i t j l (e ▸ fun z => q (.inl z))
          split_ifs at y ⊢ with z
          · exact fun a b c d v i p => (y a b c d v i p).imp fun R ⟨m, e, h⟩ => ⟨List.mem_filter.2 ⟨m, decide_eq_true fun s =>
              q (.inr ⟨R, m, by simp only [File.reads, z, if_true, e], s⟩)⟩, e, h⟩
          · exact fun a b c => (y a b c).imp fun R ⟨m, e, h⟩ => ⟨List.mem_filter.2 ⟨m, decide_eq_true fun s =>
              q (.inr ⟨R, m, by simp only [File.reads, z, if_false, e], s⟩)⟩, e, h⟩⟩
      exact of_decide_eq_true (List.mem_filter.1 a).2 b
  refine (prr_or fun γ E _ y => ?_).trans (add_le_add this le_rfl)
  obtain ⟨a, b, c, x, m, n, t⟩ := y
  exact (Classical.em _).symm.imp_left fun u => ⟨a, fun h => t (h b c (fun s i => by_contra fun z => u ⟨s, i, z⟩) x m n)⟩
end LazyTwins.StampFree
#print axioms LazyTwins.StampFree.theft_threshold
