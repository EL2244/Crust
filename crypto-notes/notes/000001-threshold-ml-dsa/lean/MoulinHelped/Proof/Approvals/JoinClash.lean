import MoulinHelped.Proof.Approvals.JoinLow
import MoulinHelped.Proof.ByteCount
import MoulinHelped.Proof.LinkMachCount
import MoulinHelped.Proof.LinkMachHit
open Common.Hop
noncomputable section
namespace MoulinHelped.Approvals.Join
open Classical Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Mch MoulinHelped.Byte
open Common (Layer Game Nothing Gains Sends onBelow)
open Common.Hop (Seen Apart reads lower)
open Common.Hop (second)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α β : Type} (k : Kit G)

def watchL : Cell ⊕ Ora → Bool := Sum.elim isHash fun _ => false
def markL : (z : Cell ⊕ Ora) → Two Cell.Ans Ora.Ans z → Bytes | .inl (.pub (.hash _)), y => List.ofFn (n := 64) y | _, _ => []
theorem markL_spread (z z' : Cell ⊕ Ora) (y') (h : watchL z) :
    (laws Cell.law Ora.law z).toOuterMeasure {y | markL z y = markL z' y'} ≤ .ofReal (1 / 2 ^ 512) := by
  rcases z with ((x | _ | _) | _ | _ | _) | z <;> try cases h
  refine le_trans ?_ (nonce_mass (integer (markL z' y')))
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact (unif (Fin 64 → Fin 256)).toOuterMeasure.mono fun y (e : List.ofFn y = _) => congrArg integer e
def points (n : ℕ) (a : LayerOutput G α) : List (Cell ⊕ Ora) := (a.2.2.seen.take n).map fun x => .inl (.pub (.hash x))
def clashL (n : ℕ) (a : LayerOutput G α) (_ : HiddenStore G × GameState G) : Lc Bool :=
  (fun l => @decide (¬ Apart markL l) (propDecidable _)) <$> reads ((points n a).filter watchL)
theorem fixed_reads (g : Tables) (l : List (Cell ⊕ Ora)) : fixed g (reads l) = .pure (l.map fun z => ⟨z, g z⟩) := by
  induction l with
  | nil => rfl
  | cons z l ih => exact (fixed_map g _ (reads l)).trans (by rw [ih, PMF.pure_map]; rfl)
theorem clash_read (g : Tables) {n : ℕ} {a : LayerOutput G α} (σ) (l : a.2.2.seen.length ≤ n) (c : Clash (hOf g) a.2.2.seen) :
    fixed g (clashL n a σ) = .pure true := by
  rw [clashL, fixed_map, fixed_reads, PMF.pure_map]
  refine congrArg PMF.pure (@decide_eq_true _ (propDecidable _) fun u => ?_)
  obtain ⟨x, mx, y, my, ne, e⟩ := c
  have mem (x) (m : x ∈ a.2.2.seen) : (⟨.inl (.pub (.hash x)), g _⟩ : (z : Cell ⊕ Ora) × Two Cell.Ans Ora.Ans z) ∈
      ((points n a).filter watchL).map fun z => ⟨z, g z⟩ :=
    List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem (by rwa [List.take_of_length_le l]), rfl⟩)
  exact ne (by simpa using u _ (mem x mx) _ (mem y my) (congrArg List.ofFn e))
theorem calls_reads (l : List (Cell ⊕ Ora)) : Law.Calls watchL (reads l : Lc _) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => Law.calls_map.2 (Law.calls_mono ih (by
      have := Bool.toNat_le (watchL z); simp only [List.length_cons]; omega))⟩

theorem only_second (p : X β) : Only (watchL · = false) (second p : Lc β) := by
  unfold second; refine only_via (fun _ _ => ?_) (only_true p); exact ⟨rfl, fun _ => trivial⟩
theorem calls_move (x : Move G) (σ : HiddenStore G × GameState G) : Law.Calls watchL (hostL k (.inl (.move x)) σ) 1 := by
  refine calls_only (only_map _ ?_) 1
  exact only_bind (p := second (real' x σ.2)) (only_second _) fun _ => trivial
theorem calls_cells {p : Sh β} {n : ℕ} (u : Law.Calls isHash p n) (z : GameState G) : Law.Calls watchL
    ((p.via fun y => (.ask (.inr y) .ret : Prog (Move G ⊕ Cell) (Two Move.Reply Cell.Ans) _)).serve below z) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (u b m)
  | ask x f ih => exact ⟨u.1, fun y => ih y (u.2 y)⟩
theorem calls_answer (s : HiddenStore G) (x : SecretCall G) (h : ¬ Low.isOra (.inr x)) : Law.Calls isHash (s.answer k x) 1 := by
  by_cases u : Sec.Hashes x
  · cases x <;> first | exact u.elim | exact (h rfl).elim | exact ⟨le_rfl, fun _ => trivial⟩
  · have v := no_plain k s x u
    cases x
    case disclose n l =>
      refine calls_only ?_ 1
      simp only [HiddenStore.answer]
      split
      · trivial
      · refine only_map _ ?_
        rename_i c _; rcases s.disclosed.lookup c with _ | x
        exacts [fun _ => trivial, trivial]
    all_goals exact calls_only v 1
theorem calls_hostL (y : StepCall G ⊕ SecretCall G) (σ : HiddenStore G × GameState G) (h : ¬ Low.isOra y) : Law.Calls watchL (hostL k y σ) 1 := by
  rcases y with (x | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, m, x⟩ | ⟨c, r, x⟩) | x
  · exact calls_move k x σ
  · exact calls_move k (.reply c r p) σ
  · exact calls_move k (.online (.next c r p)) σ
  · exact calls_move k (.online (.fastSign c ts m x)) σ
  · exact calls_move k (.online (.fastNext c r x)) σ
  · exact Law.calls_map.2 (calls_cells (calls_answer k σ.1 x h) σ.2)

theorem hostL_ora (y : StepCall G ⊕ SecretCall G) (σ : HiddenStore G × GameState G) (h : Low.isOra y) :
    ∃ f, hostL k y σ = (·, σ) <$> f ∧ Law.Plain (fun _ => true) f 1 := by
  have cell (c : Cell) : Law.Plain (fun _ => true) (.ask (.inl c) .ret : Lc c.Ans) 1 := ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  rcases y with ((_ | _ | _ | _ | (z | _ | _ | _)) | _ | _) | (f | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> try cases h
  · exact ⟨.ask (.inr z) .ret, rfl, rfl, Nat.one_pos, fun _ => trivial⟩
  · have one (p : Sh f.Ans) (c : Cell) (e : c.Ans → f.Ans) (u : p = .ask c fun y => .ret (e y)) (v : σ.1.ask f = p) :
        ∃ f', hostL k (.inr (.ask f)) σ = (·, σ) <$> f' ∧ Law.Plain (fun _ => true) f' 1 :=
      ⟨.ask (.inl c) fun y => .ret (e y), by
        show _ <$> (((·, σ.1) <$> σ.1.ask f).via _).serve below σ.2 = _
        rw [v, u]; rfl, rfl, Nat.one_pos, fun _ => trivial⟩
    rcases f with y | ⟨w, y⟩ | ⟨a, w, y⟩
    · exact one _ (.pub (.hash y)) id rfl rfl
    · have e : ∃ (c : Cell) (e : c.Ans → Stream), σ.1.ask (.g w y) = .ask c fun y => .ret (e y) := by
        rw [HiddenStore.ask]; split
        · unfold HiddenStore.own; split
          exacts [⟨.own _, _, rfl⟩, ⟨.dither .., _, rfl⟩, ⟨.own _, id, rfl⟩]
        · exact ⟨.pub (.g w y), id, rfl⟩
      obtain ⟨c, e, u⟩ := e
      exact one _ c e u rfl
    · exact one _ (.pub (.prf a w y)) id rfl rfl
theorem clash_bound (C : (Party G → Bytes) → Prog (StepCall G ⊕ SecretCall G) (Beneath G) (LayerOutput G α)) (v : Gains) (N n m : ℕ)
    (hv : v.Bounds Low.isOra C) (sends : Sends Low.isOra C N) (hn : N + m ≤ n) :
    (flat k (clashL m)).chance C ≤ v.collide 1 n (1 / 2 ^ 512) := by
  let Γ : Game (Party G → Bytes) (Beneath G) (LayerOutput G α) := flat k fun _ _ => pure true
  have profile : Γ.Profile Low.isOra (fun _ => false) fun _ => 1 := fun x σ h =>
    let ⟨f, e, u⟩ := hostL_ora k x σ h
    ⟨lower f, (congrArg lower e).trans (lower_map ..), fun _ => weigh_lower u⟩
  have e : Γ.ending watchL (fun a _ => points m a) (fun _ l => ¬ Apart markL l) = flat k (clashL m) := by
    unfold flat Game.on clashL; simp only [lower_map]; rfl
  have := (((tools.collides _ _ _ _ Γ Low.isOra watchL C).2 v 1 n profile hv).1 _ markL _ (by positivity)
    (fun z z' y' h _ _ => markL_spread z z' y' h)).2 (fun a _ => points m a)
  rw [← e]
  have owns := tools.owns _ _ _ _ _ _ _ _ (Γ.ending watchL (fun a _ => points m a) (fun _ l => ¬ Apart markL l)) Low.isOra
    (onSide watchL) C N sends
  refine (this (owns.2.2 (N + m) n hn (owns.2.1 (fun _ j => j + m) (N + m)
    ⟨fun _ => Law.spends_of_calls (k := 0) (calls_lower fun _ _ => trivial) (Nat.zero_le _) fun _ _ l => by omega,
      fun x σ j h => Law.spends_of_calls (calls_lower (calls_hostL k x σ h)) (by omega) fun _ _ l => by omega,
      fun a σ j => Law.calls_map.2 (calls_lower (Law.calls_mono (calls_reads _) ?_))⟩))).1
  refine (List.length_filter_le ..).trans ?_
  simp only [points, List.length_map, List.length_take]; omega
end MoulinHelped.Approvals.Join
