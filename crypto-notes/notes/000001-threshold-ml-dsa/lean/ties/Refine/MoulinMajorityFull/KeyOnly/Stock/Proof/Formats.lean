import Refine.MoulinMajorityFull.KeyOnly.Stock.Statement
import Refine.MoulinMajorityFull.KeyOnly.Proof.Code
import Refine.MoulinMajorityFull.Stock.Proof.Top
import Common.Tools.Law
/-! # The forger names a formatted message, and its circuits act as the forger of the game -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Approvals MoulinMajority.Approvals.Join
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly.Formats
open Classical Finset Shared.Games Moulin.Proof Common Common.Hop Shared.Gauss.Tidy KeyOnly
variable {G : Setup} {k : Kit G} {N : ℕ}

def Shaped (m : Bytes) : Prop := ∃ c m', c.length ≤ 255 ∧ m = formatted c m'
theorem formatted_shaped (c m : Bytes) : Shaped (formatted c m) := by
  have lt : c.length % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have le : c.length % 256 ≤ c.length := Nat.mod_le _ _
  have len : (c.take (c.length % 256)).length = c.length % 256 := by rw [List.length_take]; omega
  refine ⟨c.take (c.length % 256), c.drop (c.length % 256) ++ m, by omega, ?_⟩
  unfold formatted
  rw [len, List.append_assoc _ (c.take _), ← List.append_assoc (c.take _), List.take_append_drop, ← List.append_assoc]
  congr 4
  exact Fin.ext (by simp [Fin.ofNat])
def W (w : Win) : Prop := ∀ no m σ, w = .forged no m σ → Shaped m
theorem front_shaped (A : Attacker G (Stock.Forgery G)) (i) :
    Tidy' (fun _ => True) W ((·.2.1.2) <$> trimmedFront k N false (Stock.reading A) i) := by
  rw [trimmedFront, Solvers.front_alone]
  refine tidy_map' (E := fun o => W o.2.1.2) (tidy_run' _ (E := fun o : End G => ∃ w, o.1 = .inl w ∧ W w) (fun _ => True)
    (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun a s h => MoulinMajority.KeyOnly.tidy_via ?_ fun _ => tidy_free' _)
    (fun j => tidy_run' _ (E := fun o : Named G => ∃ x : Stock.Forgery G, o = x.read) (fun _ => True) (fun _ => tidy_free' _)
      (fun _ _ _ => tidy_free' _) (fun o s e => ?_)
      (fun i => tidy_map' (tidy_any' _) fun x _ => ⟨x, rfl⟩) j) i) fun _ h => h
  · obtain ⟨w, e, hw⟩ := h
    have g : KeyOnly.Gives (tested a.1 : D G _) (W ·.2) := by rw [e]; exact KeyOnly.gives_pure hw
    exact leaves_then (g s) fun r ⟨u, e, c⟩ => by show W (r.1.getD _).2; rw [e]; exact c
  · obtain ⟨x, rfl⟩ := e
    have c : x.read.Counts false := Stock.decoded_hints _
    show Tidy' _ _ (_ <$> finCombined (x.read.trim false) s)
    rw [Named.trim, if_pos c]
    refine ⟨_, rfl, ?_⟩
    rintro no m σ ⟨-, rfl, -⟩
    exact formatted_shaped _ _
theorem inner_shaped (κ : ℕ) (D : Adversary G Win) (h : ∀ i, Tidy' (fun _ => True) W (D i)) (i) :
    Tidy' (fun _ => True) (fun o => ∀ f ∈ o.forgery, Shaped f.2.1) (MoulinMajority.KeyOnly.inner G false κ D i) := by
  have h1 (i) : Tidy' (fun _ => True) (fun w => (∃ no m σ, w = .forged no m σ ∧ Shaped m) ∨ ∃ no x, w = .key no x)
      (MoulinMajority.KeyOnly.trim false <$> D i) := tidy_map' (h i) fun w hw => by
    unfold MoulinMajority.KeyOnly.trim; split_ifs with c
    · cases w with
      | forged no m σ => exact .inl ⟨no, m, σ, rfl, hw _ _ _ rfl⟩
      | _ => exact absurd c (by simp [MoulinMajority.KeyOnly.Counts])
    · exact .inr ⟨_, _, rfl⟩
  have h2 (i) : Tidy' (fun _ => True) (fun o => ∀ f ∈ o.forgery, Shaped f.2.1) ((simulator G).run (fun i => MoulinMajority.KeyOnly.trim false <$> D i) i) :=
    tidy_run' (simulator G) (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (by
      rintro _ s (⟨no, m, σ, rfl, hm⟩ | ⟨no, x, rfl⟩)
      · show ∀ f ∈ (s.2.stored[no]?.map fun y => (y.2.1.keyNo, m, σ)), Shaped f.2.1
        intro f hf
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
        exact hm
      · show ∀ f ∈ (none : Option (ℕ × Bytes × Sig)), Shaped f.2.1
        intro f hf; cases hf) h1 i
  exact tidy_run' (Reduction.oneKey G.caps κ) (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun a _ ha => by
    show ∀ f : ℕ × Bytes × Sig, f ∈ a.forgery.bind _ → Shaped f.2.1
    intro f hf
    obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 hf
    split_ifs at e
    cases e; exact ha g hg) h2 i
theorem forger_shaped (C : Box.Caps) (D3 : IdealSigner.Caller) (h3 : ∀ i, Tidy' (fun _ => True) (fun o => ∀ f ∈ o.forgery, Shaped f.2.1) (D3 i)) (i) :
    Tidy' (fun _ => True) (fun x => Shaped x.1 ∨ x.2.ct = []) (MoulinMajority.KeyOnly.forger C D3 i) := by
  have h4 (ω i) : Tidy' (fun _ => True) (fun x => ∀ f ∈ x.1, Shaped f.1) ((MoulinMajority.KeyOnly.toCoreAt C ω).run D3 i) :=
    tidy_run' _ (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun a _ ha => by
      show ∀ f : Bytes × Sig, f ∈ a.forgery.bind _ → Shaped f.1
      intro f hf
      obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 hf
      split_ifs at e
      cases e; exact ha g hg) h3 i
  intro ω
  exact tidy_run' _ (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun a _ ha => by
      show Shaped (a.1.getD _).1 ∨ (a.1.getD _).2.ct = []
      rcases e : a.1 with _ | f
      · exact .inr rfl
      · exact .inl (ha f e)) (h4 ω) _
structure Good (F : Ladder.KeyOnly .rom) : Prop where
  out : ∀ i, Tidy' (fun _ => True) (fun x => Shaped x.1 ∨ x.2.ct = []) (F i)
theorem leaves_of {Q α : Type} {R : Q → Type} {E : α → Prop} : ∀ {p : Common.Prog Q R α}, Tidy' (fun _ => True) E p → Leaves E p
  | .ret _, h => h
  | .draw _ _, h => fun b => leaves_of (h b)
  | .ask _ _, h => fun r => leaves_of (h.2 r)
/-- The forger of the game behind the relay. -/
abbrev named (k : Kit G) (N κ : ℕ) (A : Attacker G (Stock.Forgery G)) : Ladder.KeyOnly .rom :=
  MoulinMajority.KeyOnly.forger G.caps (MoulinMajority.KeyOnly.inner G false κ (trimmedIdeal k N false (Stock.reading A)))
theorem named_good (κ : ℕ) (A : Attacker G (Stock.Forgery G)) : Good (named k N κ A) := by
  have h := @front_shaped G k N A
  unfold named trimmedIdeal
  generalize trimmedFront k N false (Stock.reading A) = B at h ⊢
  have h' := @tidy_reduced G k W (fun i => (·.2.1.2) <$> B i) h
  generalize MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) = D at h' ⊢
  exact ⟨forger_shaped G.caps _ (inner_shaped κ D h')⟩
theorem tidy_probing {E : Bytes × Sig → Prop} {F : Ladder.KeyOnly .rom} (h : ∀ i, Tidy' (fun _ => True) E (F i)) (pre S i) :
    Tidy' (fun _ => True) E ((probing pre S).run F i) :=
  tidy_run' (probing pre S) (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun _ _ e => e) h i
theorem all_format {Q : Type} {R : Q → Type} {o : Q → Bool} {p p' p'' : Common.Prog Q R (Bytes × Sig)}
    (h : Tidy' (fun _ => True) (fun x => Shaped x.1 ∨ x.2.ct = []) p) (e : Quantum.Same p p') (e' : Quantum.SameOnTables o p' p'') :
    AllFormat o p'' := fun σ host s st y hy => lawWith_leaves (leaves_of h) s y (by rw [(e σ host s).trans (e' σ host s st)]; exact hy)
theorem Good.plain {F : Ladder.KeyOnly .rom} (g : Good F) {i p' p''} (e : Quantum.Same (F i) p')
    (e' : Quantum.SameOnTables (fun _ => true) p' p'') : AllFormat (fun _ => true) p'' := all_format (g.out i) e e'
theorem Good.probed {F : Ladder.KeyOnly .rom} (g : Good F) {pre S i p' p''} (e : Quantum.Same ((probing pre S).run F i) p')
    (e' : Quantum.SameOnTables Sum.isLeft p' p'') : AllFormat Sum.isLeft p'' := all_format (tidy_probing g.out pre S i) e e'
theorem front_reading (A : Attacker G (Stock.Forgery G)) :
    trimmedFront k N false (Stock.reading A) = front k 0 (adversaryBy k N stockLast A) := front_map (r := Stock.Forgery.read) A
theorem same_named (ok : k.Ok) (κ : ℕ) (A : Attacker G (Stock.Forgery G)) (i) :
    Quantum.Same (named k N κ A i) ((stockForger k N κ).run A i) := by
  obtain ⟨-, ideal, -⟩ := Solvers.solvers_named.2 G k N _ stockLast ok fun o s => finCombined_calls _ s
  have e₀ : trimmedIdeal k N false (Stock.reading A) =
      MoulinMajority.reduced (k := k) fun j => (·.2.1.2) <$> front k 0 (adversaryBy k N stockLast A) j := by
    rw [trimmedIdeal, front_reading]
  unfold named
  exact e₀ ▸ (ideal κ false).2.2.1.1 A i
theorem same_probing (ok : k.Ok) (κ : ℕ) (A : Attacker G (Stock.Forgery G)) (pre S i) :
    Quantum.Same ((probing pre S).run (named k N κ A) i) (((stockForger k N κ).comp (probing pre S)).run A i) := by
  rw [tools.composes]
  exact same_run _ (same_named ok κ A) i
/-- Each choice of registers serves, for the three circuits that count. -/
theorem serves (ok : k.Ok) {A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Stock.Forgery G)} {q d h M : ℕ}
    (hA : A.Caps Move.isOra 1 q d h) (hs : Sends Move.isOra A.shadow M) :
    (∀ z : Coding (overKem k N stockLast (ManyKeys.toMany k)) fun _ => false, z.Serves A q d (ownKem M + 2 * h)) ∧
    ∀ κ, (∀ x : Coding (stockForger k N κ) fun _ => true, x.Serves A q d (ownIdeal M + 2 * h)) ∧
      ∀ pre S (x : Coding ((stockForger k N κ).comp (probing pre S)) Sum.isLeft), x.Serves A q d (ownIdeal M + 2 * h) := by
  have u : UnderKeyOnly k N false (Stock.reading A.shadow) 0 q d (h + own M) 0 := fun _ =>
    ⟨add_nonneg (sq_nonneg _) le_rfl, fun _ _ _ _ _ => add_nonneg (sq_nonneg _) le_rfl⟩
  obtain ⟨⟨⟨⟨z₀⟩, n⟩, a⟩, b⟩ := circuits_of (r := Stock.Forgery.read) ok hA hs rfl u []
  refine ⟨fun z => (a z (fun κ => (n κ).1.some) fun κ => (n κ).2.some).1, fun κ => ⟨fun x => ?_, fun pre S x => ?_⟩⟩
  · have := ((a z₀ (Function.update (fun κ => (n κ).1.some) κ x) fun κ => (n κ).2.some).2.1 κ).1
    rwa [Function.update_self] at this
  · obtain ⟨-, ⟨-, n'⟩, c⟩ := b 814 pre S le_rfl (by norm_num)
    have := ((c z₀ (Function.update (fun κ => (n' κ).1.some) κ x) fun κ => (n' κ).2.some).2.1 κ).1
    rwa [Function.update_self] at this
theorem forger_formats : ForgerFormats := by
  intro G k N κ M ok A q d h hA hs n
  have good := named_good (k := k) (N := N) κ A.shadow
  obtain ⟨a, b⟩ := (serves (N := N) ok hA hs).2 κ
  exact ⟨fun x i => good.plain (same_named ok κ A.shadow i) ((a x).2 i),
    fun pre S x i => good.probed (same_probing ok κ A.shadow pre S i) ((b pre S x).2 i)⟩
end Refine.MoulinMajorityFull.KeyOnly.Formats
