import Ml87.Quantum.Proof.OpensPlan
import Ml87.Quantum.Proof.SquaredStem
import Quantum.Proof.BaseServe
import Common.OracleGames.Proof.AlikeLaw
import Common.Laws
import Common.Prog
import Common.Oracle
import Ml87.Common.Dist
import Ml87.Common.Tools.Mean
-- A copy of `Quantum.Proof.OpensGameRule` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Opens: from a tree that plays the two games to the rule -/
noncomputable section
namespace Quantum.Opened.Game
open Classical Common Common.Tell
variable {Q Q' M α β Ω σ Z Y J K C : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

theorem chanceOn_alike [Fintype Ω] [Nonempty Ω] {D D' : Player R α} (a : Alike D D') (o : Q → Bool)
    (h : Ω → (x : Q) → σ → R x × σ) (O : Ω → σ → (x : Q) → R x) (s : σ) (E : α → Ω → σ → Prop) :
    chanceOn o h O s D E = chanceOn o h O s D' E := by
  unfold chanceOn
  simp only [Telling.valued.1, Quantum.mean, a.lawWith_eq]
variable (o : Q → Bool) (an : (x : Q) → M → Common.Coin.Prog Q' R' (R x × M))
/-- The host of via. -/
def host (c : Bool × Q) (m : M) : Player R' (R c.2 × M) :=
  if asks o c then (fun r => (r.1, m)) <$> flagged true (an c.2 m) else flagged false (an c.2 m)
variable {o an} {o' : Q' → Bool}
theorem host_ask (hp : Passes o o' an) {c : Bool × Q} (hc : asks o c) (m : M) :
    (∃ r, firstCall (an c.2 m) = none ∧ host o an c m = .ret (r, m)) ∨
    ∃ y, ∃ ρ : R' y → R c.2, o' y ∧ firstCall (an c.2 m) = some y ∧
      host o an c m = .ask (true, y) fun r => .ret (ρ r, m) := by
  have pl := (hp c.2 m).2 (by simpa [asks] using (Bool.and_eq_true_iff.1 hc).2)
  unfold host
  rw [if_pos hc]
  generalize an c.2 m = p at pl
  cases p with
  | ret r => exact .inl ⟨r.1, rfl, rfl⟩
  | coin n k => exact pl.elim
  | ask y k =>
    have e (r) : ∃ v, k r = .ret v := by
      have := pl.2.2 r
      cases hk : k r with
      | ret v => exact ⟨v, rfl⟩
      | coin n k => rw [hk] at this; exact this.elim
      | ask y k => rw [hk] at this; exact absurd this.2.1 (lt_irrefl 0)
    choose v hv using e
    obtain rfl : k = fun r => .ret (v r) := funext hv
    exact .inr ⟨y, fun r => (v r).1, pl.1, rfl, rfl⟩
variable (G : Opening R' Z Y J K C)
theorem served_rest (hp : Passes o o' an) {st : Bool × Q → Bool × Q} (m : M) (a : Option (J × K)) {l : List (Bool × Q)}
    (ha : ∀ c, asks o c → st c ∈ l → (firstCall (an c.2 m)).bind G.names = a) (f : Player R β)
    (hf : Stems (asks o) st f l 0) : ∃ g : Player R' β, f.serve (host o an) m = (·, m) <$> g ∧ Names G o' a g := by
  induction f with
  | ret b => exact ⟨.ret b, rfl, trivial⟩
  | draw p k ih => exact hf.elim
  | ask c k ih =>
    obtain ⟨hc, hf⟩ := hf
    by_cases hl : st c ∈ l
    · rw [if_pos hl] at hf
      choose g hg using fun r => ih r (hf r)
      rcases host_ask hp hc m with ⟨r, _, e⟩ | ⟨y, ρ, hy, f1, e⟩
      · exact ⟨g r, by rw [Prog.serve, e]; exact (hg r).1, (hg r).2⟩
      · refine ⟨.ask (true, y) fun r => g (ρ r), ?_, by simpa [asks] using hy, ?_, fun r => (hg _).2⟩
        · rw [Prog.serve, e]; exact congrArg (Prog.ask (true, y)) (funext fun r => (hg (ρ r)).1)
        · have := ha c hc hl; rwa [f1] at this
    · rw [if_neg hl] at hf; exact absurd hf.1 (lt_irrefl 0)
theorem names_named {a : Option (J × K)} {g : Player R' β} (h : Names G o' a g) : Names G o' (named G g) g := by
  cases g with
  | ret b => trivial
  | draw p k => exact h.elim
  | ask c k => exact ⟨h.1, rfl, fun r => by rw [show named G (.ask c k) = a from h.2.1]; exact h.2.2 r⟩
theorem served (hp : Passes o o' an) {stem : Q → Q}
    (hn : ∀ x s, o x → (firstCall (an (stem x) s)).bind G.names = (firstCall (an x s)).bind G.names) (m : M)
    (f : Player R β) (hf : Stems (asks o) (Prod.map id stem) f [] 1) :
    ∃ g : Player R' β, f.serve (host o an) m = (·, m) <$> g ∧ Names G o' (named G g) g := by
  cases f with
  | ret b => exact ⟨.ret b, rfl, trivial⟩
  | draw p k => exact hf.elim
  | ask c k =>
    have oo {c : Bool × Q} (h : asks o c) : o c.2 := (Bool.and_eq_true_iff.1 h).2
    have h0 : Stems (asks o) (Prod.map id stem) (.ask c k : Player R β) [Prod.map id stem c] 0 :=
      ⟨hf.1, by rw [if_pos (List.mem_singleton_self _)]; have := hf.2; rw [if_neg List.not_mem_nil] at this; exact this.2⟩
    obtain ⟨g, e, n⟩ := served_rest G hp m ((firstCall (an c.2 m)).bind G.names) (fun c' hc' mem => by
      have : stem c'.2 = stem c.2 := congrArg Prod.snd (List.mem_singleton.1 mem)
      rw [← hn _ _ (oo hc'), this, hn _ _ (oo hf.1)]) _ h0
    exact ⟨g, e, names_named G n⟩
theorem spends_false (p : Common.Coin.Prog Q' R' β) (n : ℕ) {P : β → ℕ → Prop} (h : ∀ b, P b n) :
    Law.Spends (asks o') (flagged false p) n P := by
  induction p with
  | ret b => exact h b
  | coin k f ih => exact fun b _ => ih b
  | ask y f ih => exact ⟨by simp [asks], fun r => by simpa [asks] using ih r⟩
theorem caps_via (hp : Passes o o' an) {t : Tree S (Bool × Q) (Flag R) α} {ok ok' q d n} (ht : t.Caps (asks o) ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve (host o an) s)) (m : M) :
    (t.serve (host o an) (fun a s => .ret (a, s)) m).Caps (asks o') ok' q d n := by
  induction t generalizing m q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) m
  | act j op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) m⟩
  | layer l f k ih => exact ⟨fun x => hok _ _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 m⟩
  | ask c k ih =>
    refine caps_after.2 ?_
    by_cases hc : asks o c
    · have h1 := ht.1; have h2 := ht.2
      simp only [hc, Bool.toNat_true] at h1 h2
      rcases host_ask hp hc m with ⟨r, _, e⟩ | ⟨y, ρ, hy, _, e⟩ <;> rw [e]
      · exact (ih r (h2 r) m).mono (fun _ e => e) le_rfl le_rfl (Nat.sub_le _ _)
      · have : asks o' (true, y) = true := by simpa [asks] using hy
        refine ⟨by rw [this]; exact h1, fun r => ?_⟩
        rw [this]; exact ih _ (h2 _) m
    · have h2 := ht.2
      simp only [Bool.eq_false_iff.2 hc, Bool.toNat_false, Nat.sub_zero] at h2
      rw [host, if_neg hc]
      exact spends_false _ _ fun r => ih r.1 (h2 r.1) r.2
theorem opensRule_of (g : GameOpens) : OpensRule := by
  intro Q α R A o stem q d h ⟨unit, caps⟩ Q' M Z Y J K C R' _ _ _ _ _ _ _ o' an m₀ G win hp hn law Pr
  have sv := fun m (f : Player R A.S.V) => served G hp hn m f
  have al := shadow_serve (h := host o an) (fun a s => .ret (a, s)) (caps ())
    (fun f hf => stays_of_eq fun s => let ⟨g, e, _⟩ := sv s f hf; ⟨g, e⟩) A.start m₀
  rw [show (fun r : α × M => (Prog.ret (r.1, r.2) : Player R' (α × M))) = .ret from rfl, bind_ret] at al
  have cp := caps_via (ok' := fun f => Names G o' (named G f) f) hp (caps ()) (fun f s hf => by
    obtain ⟨g, e, n⟩ := sv s f hf
    rw [e, Functor.map_map]; simpa using n) m₀
  have key := g Q' (α × M) Z Y J K C R' A.S G o' _ A.start q d h win law unit cp
  simp only [← chanceOn_alike al] at key
  refine key.trans (le_of_eq ?_)
  ring
end Quantum.Opened.Game
