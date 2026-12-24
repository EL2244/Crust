import RobustTables.Witness.Batches.Run.Plan
import RobustTables.Proof.Batches.Leaves.Runs

/-! # An honest run of a batch on messages: from functions in place of the hashes to random oracles -/
noncomputable section
namespace RobustTables.Batch.Witness.Run
open Common Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting RobustTools RobustTools.Extra
open RobustTools.Witness.Batch
open RobustTables.Batch.Leaves (calls_via zero_bind bind_zero)
open scoped ENNReal

section Engine
variable {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {α : Type}
/-- The call goes to the chain. -/
def chained : G.Hash → Bool | .chain .. => true | _ => false
def chained' : G.Hash ⊕ E.Hash → Bool := Sum.elim chained fun _ => false
/-- The call may reach the chain. -/
def chains : E.Call → Bool | .inl z => chained' z | .inr (.reply ..) => true | _ => false
theorem calls_grow (d j) (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) : ∀ n, (grow (call (R := Setting.Hash.Ans G)) d j (fun i z => pure (f i z)) n).Calls chained 0
  | 0 => trivial
  | n + 1 => zero_bind (calls_grow d j f n) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem calls_trees (P : G.Program) (d m) : ∀ l, (trees (call (R := Setting.Hash.Ans G)) P d m l).Calls chained 0
  | [] => trivial
  | j :: l => zero_bind (calls_grow d j (fun i _ => m.part j i) _) fun _ => zero_bind (calls_trees P d m l) fun _ => trivial
theorem calls_speaks (L : G.Live) (t j) : (speaks (E := E) X L t j).Calls chained 0 := by
  refine Calls.ite (Calls.map ?_) trivial
  unfold Live.send
  dsimp only
  split_ifs
  exacts [zero_bind (calls_grow _ _ (fun i z => (L.message t j E.entry z).part j i) _).map fun _ => trivial, trivial, trivial]
theorem calls_hears (L : G.Live) (t j e) : (hears (E := E) X L t j e).Calls chained 1 := by
  refine bind_zero ?_ fun o => by cases o; exacts [trivial, (calls_speaks ..).map]
  unfold advance
  dsimp only
  split
  · trivial
  refine Calls.ite trivial ⟨le_rfl, fun a => ?_⟩
  have tr (c : Prop) [Decidable c] (m) {β : Type} (f : _ → β) : ((if c then trees (call (R := Setting.Hash.Ans G)) L.req.prog L.view.now m L.req.prog.dealers.toList else pure 0) >>=
      fun z => pure (f z)).Calls chained 0 := zero_bind (Calls.ite (calls_trees ..) trivial) fun _ => trivial
  change Prog.Calls chained (ite _ _ _) 0
  split_ifs with a b <;> first | exact ⟨le_rfl, fun _ => (calls_trees ..).map⟩ | exact ⟨le_rfl, fun _ => trivial⟩ | exact (calls_trees ..).map | trivial
theorem calls_engine {x : Prog G.Hash (Setting.Hash.Ans G) α} {n} (h : x.Calls chained n) : (x.via (hashOf (E := E))).Calls chained' n := by
  simpa using Calls.via (k := 1) (o' := chained' (E := E)) (fun z => by simpa [hashOf, chained'] using Calls.call (o := chained' (E := E)) (.inl z)) h
theorem calls_commits (m i n k u x) : (commits' X hashOf' (parties X hashOf) m i n k u x).Calls (chained' (E := E)) 0 :=
  Calls.ite (zero_bind trivial fun _ => zero_bind (calls_via (fun _ => Calls.call_zero rfl 0) _ 0) fun _ => trivial) trivial
theorem calls_latches (m : E.Mem) (a) : (latches hashOf' False m a).Calls (chained' (E := E)) 0 := (calls_via (fun _ => Calls.call_zero rfl 0) _ 0).map
theorem calls_host (z : E.Call) (s) : (host X z s).Calls chained' (chains z).toNat := by
  obtain ⟨m, x⟩ := s
  rcases z with (z | z) | z
  · exact (Calls.call (o := chained') (.inl z)).map
  · exact (Calls.call (o := chained') (.inr z)).map
  have run {i n} {f : Course G → RobustTools.Witness.Batch.Code E (E.Answer × E.Mem × E.Held)} {k} (h : ∀ u, (f u).Calls chained' k) :
      ((m.runs i n).elim (pure (.refused, m, x)) f).Calls chained' k := by cases m.runs i n; exacts [trivial, h _]
  cases z <;> simp only [host, Extra.front]
  case fix => trivial
  case draw => exact Calls.map (by simp only [parties]; exact Calls.ite (Calls.sample _ _).map trivial)
  case start i name priv =>
    refine zero_bind ?_ fun ⟨o, _⟩ => by cases o; exacts [trivial, (calls_commits ..).map]
    simp only [parties]
    split
    exacts [trivial, Calls.ite ⟨le_rfl, fun _ => trivial⟩ trivial]
  case root => exact run fun _ => Calls.ite trivial trivial
  case list i n l =>
    refine run fun _ => Calls.ite (zero_bind (calls_via (fun _ => Calls.call_zero rfl 0) _ 0) fun _ => Calls.ite trivial (Calls.ite trivial
      (Calls.ite (calls_latches ..).map (zero_bind (calls_latches ..) fun _ => zero_bind ?_ fun _ => trivial)))) trivial
    simp only [parties]
    cases x.runs i n
    exacts [trivial, (calls_engine (calls_speaks ..)).map]
  case reply i n e =>
    refine run fun _ => Calls.ite (Calls.ite trivial (bind_zero ?_ fun ⟨o, _⟩ => ?_)) trivial
    · simp only [parties]
      cases x.runs i n
      exacts [trivial, (calls_engine (calls_hears ..)).map]
    · rcases o with _ | ⟨_, _ | _⟩
      exacts [trivial, (calls_commits ..).map, trivial]
  case ready => exact run fun _ => Calls.ite (zero_bind (calls_latches ..) fun _ => Calls.ite trivial trivial) trivial
  case result => trivial
  all_goals exact run fun _ => Calls.ite trivial trivial

variable {P : G.Program}
variable (P) in
/-- The table holds an answer of the chain from which the program reads a coin that meets a node. -/
def Struck (T : Tab (Setting.Hash.Ans G)) : Prop := ∃ r d e a c, T (.chain r d e) = some a ∧ SeedEngine.Meets (G.ring c).node (P.coins r a.2 c).2
/-- If all runs under functions whose coins meet no node end in `Φ`, then so do all runs over the random oracles in which no coin meets a node. -/
theorem sure_off {x : RobustTools.Witness.Batch.Code E α} {Φ} {g₀ : Fn E} (miss : Misses P g₀) (h : ∀ g, Misses P g → Sure g x Φ) :
    ∀ r ∈ (lawWith (oracles E) x (fun _ => none, fun _ => none)).support, ¬ Struck P r.2.1 → Φ r.1 := by
  have key (x : RobustTools.Witness.Batch.Code E α) (s : Tab (Setting.Hash.Ans G) × (E.Hash → Option G.Dg)) :
      ∀ r ∈ (lawWith (oracles E) x s).support, ((∀ z a, s.1 z = some a → r.2.1 z = some a) ∧
        ∀ z a, s.2 z = some a → r.2.2 z = some a) ∧ ∀ g : Fn E, (∀ z a, r.2.1 z = some a → g (.inl z) = a) →
          (∀ z a, r.2.2 z = some a → g (.inr z) = a) → Sure g x Φ → Φ r.1 := by
    induction x generalizing s with
    | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨fun _ _ => id, fun _ _ => id⟩, fun _ _ _ => id⟩
    | draw l k ih =>
      intro r hr
      obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ⟨(ih b s r hr).1, fun g a a' k => (ih b s r hr).2 g a a' (k b)⟩
    | ask x k ih =>
      intro r hr
      obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨h1, h2⟩ := ih o.1 o.2 r hr
      rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      · exact ⟨⟨fun z a e => h1.1 _ _ (SeedEngine.Proof.Chain.ro_extends hy z a e), h1.2⟩, fun g a a' k => h2 g a a' (a x _ (h1.1 _ _ (SeedEngine.Proof.Chain.ro_holds hy)) ▸ k)⟩
      · exact ⟨⟨h1.1, fun z a e => h1.2 _ _ (SeedEngine.Proof.Chain.ro_extends hy z a e)⟩, fun g a a' k => h2 g a a' (a' x _ (h1.2 _ _ (SeedEngine.Proof.Chain.ro_holds hy)) ▸ k)⟩
  intro r hr no
  refine (key x _ r hr).2 (fun | .inl z => (r.2.1 z).getD (g₀ (.inl z)) | .inr z => (r.2.2 z).getD (g₀ (.inr z))) (fun z a e => by simp [e]) (fun z a e => by simp [e])
    (h _ fun k d e c hit => ?_)
  cases y : r.2.1 (.chain k d e) with
  | none => exact miss k d e c (by simpa only [y, Option.getD_none] using hit)
  | some a => exact no ⟨k, d, e, a, c, y, by simpa only [y, Option.getD_some] using hit⟩
/-- Each call of the chain meets a node with chance at most `15/k` for each ring. -/
theorem struck_le (fair : P.Fair) {x : RobustTools.Witness.Batch.Code E α} {n : ℕ} (h : x.Calls chained' n) :
    mean (lawWith (oracles E) x (fun _ => none, fun _ => none)) (fun r => ind (Struck P r.2.1)) ≤ n * ∑ c, 15 / (residues (G.ring c).Λ : ℝ≥0∞) := by
  refine (mean_lawWith_le_calls (h := oracles E) (Ψ := fun s => ind (Struck P s.1)) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun z s _ _ _ => ?_) h.law (Prog.Calls.none x 0).law trivial).trans
    (by rw [ind_neg (fun ⟨_, _, _, _, _, y, _⟩ => nomatch y), zero_add])
  rcases z with z | z
  swap
  · exact (mean_map ..).le.trans (mean_le _ fun _ _ => le_self_add)
  refine (mean_map ..).le.trans ?_
  change mean (ro (Hash.law G) z s.1) (fun r => ind (Struck P r.2)) ≤ _
  rcases y : s.1 z with _ | w
  swap
  · rw [ro_some _ y, mean_pure]; exact le_self_add
  rw [ro_none _ y, mean_map]
  by_cases ch : ∃ r d e, z = .chain r d e
  · obtain ⟨r, d, e, rfl⟩ := ch
    calc _ ≤ mean (unif (G.Dg × G.Coins × G.Tail)) fun a => ind (Struck P s.1) + ind (∃ c ∈ univ, SeedEngine.Meets (G.ring c).node (P.coins r a.2 c).2) :=
          mean_mono _ fun a _ => (ind_mono fun ⟨r', d', e', a', c, u, hit⟩ => ?_).trans (ind_or_le _ _)
      _ ≤ _ := by
          rw [mean_add, mean_const, show (chained' (E := E) (.inl (.chain r d e))).toNat = 1 from rfl, Nat.cast_one, one_mul]
          exact add_le_add_right ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun c _ => SeedEngine.Proof.Honest.mean_meets fair r c)) _
    by_cases same : (Hash.chain r' d' e' : G.Hash) = .chain r d e
    · cases same
      cases (@update_self _ (fun z => Option (Setting.Hash.Ans G z)) (_) (.chain r d e) (some a) s.1).symm.trans u
      exact .inr ⟨c, mem_univ c, hit⟩
    · exact .inl ⟨r', d', e', a', c, (update_of_ne same ..).symm.trans u, hit⟩
  · exact (mean_le _ fun a _ => ind_mono fun ⟨r', d', e', a', c, u, hit⟩ =>
      ⟨r', d', e', a', c, (update_of_ne (fun x => ch ⟨_, _, _, x.symm⟩) ..).symm.trans u, hit⟩).trans le_self_add
end Engine

/-! ## The calls of the coordinator -/
open MoulinTables
open MoulinTables.Run (Frame)
variable {p : MoulinTables.Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Rules F ∅ C'} {c : Choice Y E} {β : Type}
/-- The move may reach the chain. -/
def reaches : Bytes ⊕ Turn Y E → Bool | .inr (.hash z) => chained' z | .inr (.post _ _ (.reply _)) => true | _ => false
theorem calls_all {S : Finset p.Party} {z : p.Party → β} {f : p.Party → Player Y E β} {k} (h : ∀ j, Prog.Calls reaches (f j) k) : Prog.Calls reaches (all S z f) (#S * k) := by
  rw [all, ← length_toList]
  induction S.toList generalizing z with
  | nil => trivial
  | cons j l ih => rw [List.foldlM_cons]; exact Calls.bind_le (h j).map (fun _ => ih) (by rw [List.length_cons]; nlinarith)
theorem calls_none {S : Finset p.Party} {z : p.Party → β} {f : p.Party → Player Y E β} (h : ∀ j, Prog.Calls reaches (f j) 0) : Prog.Calls reaches (all S z f) 0 := calls_all h
theorem calls_asks {x : Turn Y E} (h : reaches (.inr x) = false) : Prog.Calls reaches (asks x) 0 := Calls.call_zero h 0
theorem calls_tally (κ o) : Prog.Calls reaches (tally c κ o) 0 :=
  zero_bind (calls_asks rfl) fun _ => zero_bind (calls_none fun _ => (calls_asks rfl).map) fun _ => calls_none fun _ => (calls_asks rfl).map
theorem calls_rounds (notes) : ∀ n r d o, Prog.Calls reaches (rounds X c notes n r d o) (n * (#c.o.crew + 1))
  | 0, _, _, _ => trivial
  | n + 1, _, _, _ => Calls.bind_le (Calls.call_one _) (fun _ => Calls.bind (calls_all (k := 1) fun _ => (Calls.call_one _).map) fun _ => calls_rounds notes n ..) (by nlinarith)
theorem calls_coordinator : Prog.Calls reaches (coordinator X c) ((c.prog X).last * (#c.o.crew + 1)) :=
  zero_bind (calls_asks rfl) fun _ => zero_bind (calls_asks rfl) fun _ => zero_bind (calls_none fun _ => (calls_asks rfl).map) fun _ => zero_bind (calls_asks rfl) fun _ =>
    zero_bind (calls_none fun _ => calls_asks rfl) fun _ => zero_bind (calls_tally ..) fun _ => bind_zero (calls_rounds ..) fun _ => zero_bind (calls_tally ..) fun _ =>
      zero_bind (calls_none fun _ => (calls_asks rfl).map) fun _ => calls_none fun _ => calls_asks rfl

end RobustTables.Batch.Witness.Run
