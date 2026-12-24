import Common.Hops.Proof.Mono
import MoulinMajority.Proof.LinkCountAll
import MoulinMajority.Proof.LinkFindPlan
import MoulinMajority.Proof.LinkFindSliceCount
import MoulinMajority.Proof.LinkMachClash
open Common Common.Hop
noncomputable section
namespace MoulinMajority.ByteBlame.Finding.Slice
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Road
open Common (Game Gains)
open Common.Hop (val play lower Seen logger)
open scoped ENNReal
variable {G : Setup} {α : Type} {N : ℕ} {g : Fix'}

def points (F : Firsts G) : List X := F.flatMap fun y => if Batch y.2.2.task then y.2.2.task.partyList.flatMap fun i =>
  (List.range 64).map (fun c => (false, encode [le 64 (((y.2.1.2.1 i).bind (·.getRight?)).getD 0), le 2 (y.2.2.task.number i), le 2 c])) ++
    y.2.2.task.partyList.map fun j => (true, encode (keyAt y.2.2 i j)) else []
theorem points_length (ok : G.Ok) (F : Firsts G) : (points F).length ≤ 2 ^ 15 * F.length := by
  induction F with
  | nil => exact le_rfl
  | cons y F ih =>
    rw [points, List.flatMap_cons, List.length_append, List.length_cons]
    refine (add_le_add ?_ ih).trans (le_of_eq (by ring : 2 ^ 15 + 2 ^ 15 * F.length = _))
    split_ifs with b
    · have l : y.2.2.task.partyList.length ≤ 128 := (length_sort _).trans_le ((card_le_card b.1.1).trans (card_on ok _))
      simp only [List.length_flatMap, List.length_append, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      nlinarith
    · exact Nat.zero_le _
def toW (e : Dig ⊕ ℕ) (h : Low N e) : W N := match e, h with | .inl d, _ => .inl d | .inr c, h => .inr ⟨c, h c rfl⟩
theorem toW_ne {e e' h h'} (n : e ≠ e') : toW (N := N) e h ≠ toW e' h' := by
  rcases e with d | c <;> rcases e' with d' | c'
  exacts [fun h => n (congrArg _ (Sum.inl.inj h)), nofun, nofun, fun h => n (congrArg _ (congrArg Fin.val (Sum.inr.inj h)))]
theorem cell_val (b : Bool) (y : List Bytes) (e h) : cellAt g e (if b then "key" else "seed") y = valAt g ((b, encode y), toW (N := N) e h) := by
  rcases e with d | c
  · exact congrArg (fun p => (g (.inr (.pub (.g (lab b) p))) : Stream)) (by simp [encode_form])
  · rfl
theorem of_collided {F : Firsts G} (h : Collided g N F) : ∃ x ∈ points F, Rare fun w : W N => valAt g (x, w) := by
  obtain ⟨y, my, b, i, mi, x, hx, e, e', n, l, l', u⟩ := h
  have fin (c : Bool) (p : List Bytes) (m : (c, encode p) ∈ points F) (hx : x = (if c then "key" else "seed", p)) :
      ∃ x ∈ points F, Rare fun w : W N => valAt g (x, w) := by
    subst hx
    rw [cell_val c p e l, cell_val c p e' l', read_head, read_head] at u
    exact ⟨_, m, _, _, toW_ne n, List.ofFn_injective u⟩
  rcases hx with ⟨v, c, e1, lt, hx⟩ | ⟨j, mj, hx⟩
  · refine fin false _ (List.mem_flatMap.2 ⟨y, my, ?_⟩) hx
    rw [if_pos b]
    exact List.mem_flatMap.2 ⟨i, mem_olds.2 mi, List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_range.2 lt, by rw [e1]; rfl⟩)⟩
  · refine fin true _ (List.mem_flatMap.2 ⟨y, my, ?_⟩) hx
    rw [if_pos b]
    exact List.mem_flatMap.2 ⟨i, mem_olds.2 mi, List.mem_append_right _ (List.mem_map.2 ⟨j, mem_olds.2 mj, rfl⟩)⟩
instance (z : Z ⊕ X) : Countable (V₂ N z) := by
  rcases z with z | x
  exacts [bothCountable z, (inferInstance : Countable (W N → Stream))]
def rare : (z : Z ⊕ X) → Set (V₂ N z) | .inl _ => ∅ | .inr _ => {f | Rare f}
theorem fixed_logged (g : (z : Z ⊕ X) → V₂ N z) (L : List X) (l : Seen (V₂ N)) : fixed g ((L.mapM (testOne N)).serve (logger Sum.isRight) l) =
    .pure (L.map fun x => decide (Rare (g (.inr x))), (L.map fun x => (⟨.inr x, g (.inr x)⟩ : (z : Z ⊕ X) × V₂ N z)).reverse ++ l) := by
  induction L generalizing l with
  | nil => rfl
  | cons x L ih =>
    rw [List.mapM_cons, serve_bind', fixed_bind]
    refine (PMF.pure_bind ..).trans ?_
    rw [serve_bind', fixed_bind, ih, PMF.pure_bind]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc]; rfl
theorem firsts_le (μ : Watch G) (z s x y) : (μ.note z s x y).firsts.length ≤ μ.firsts.length + 1 := by
  cases x with
  | step l r p =>
    simp only [Watch.note]
    rcases l.runBelow with e | e
    · simp only [Sum.elim_inl]; split_ifs <;> simp
    · simp
  | sec x _ => cases x <;> exact Nat.le_succ _
  | _ => exact Nat.le_succ _
variable (k : Kit G) (N)
def lastAll (_ : α) (σ : Mach G) : Mc Bool := tests (testAll N) (points σ.2.firsts)
def sliced (α : Type) : Game (Party G → Bytes) (Vault.Reply (G := G)) α := .on (ν₂ N) ((firstM k).via (route N))
  (fun x σ => (hostM k x σ).via (route N)) fun _ σ => tests (testOne N) (points σ.2.firsts)
theorem calls_tests (L : List X) : Law.Calls Sum.isRight (tests (testOne N) L) L.length := Law.calls_map.2 (by
  induction L with
  | nil => trivial
  | cons x L ih => rw [List.mapM_cons]; exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun v => calls_add (m := 0) (p := L.mapM (testOne N)) (f := fun l => pure (decide (Rare v) :: l)) ih fun _ => trivial⟩)
theorem chance_le (ok : k.Ok) (hN : N ≤ 2 ^ 300) (B : Linking.Above G α) (u : Gains) (m n : ℕ) (hu : u.Bounds Vault.isOra B)
    (sends : Common.Sends Vault.isOra B m) (hn : (2 ^ 15 + 1) * m ≤ n) :
    (Game.on ν (firstM k) (hostM k) (lastAll N)).chance B ≤ max 0 (u.search 1 n (1 / 2 ^ 512)) := by
  let Γ := sliced N k α
  have profile : Γ.Profile Vault.isOra (fun _ => false) fun _ => 1 := fun x σ h =>
    let ⟨f, e, w⟩ := host_ora k x σ h
    ⟨lower (f.via (route N)), (congrArg (fun p => lower (Prog.via (route N) p)) e).trans
      ((congrArg lower (Hop.via_map ..)).trans (lower_map ..)), fun _ => weigh_lower (plain_route w)⟩
  have owns := tools.owns _ _ _ _ _ _ _ _ Γ Vault.isOra (onSide Sum.isRight) B m sends
  have own : Γ.Own Vault.isOra (onSide Sum.isRight) B n := owns.2.2 _ n hn (owns.2.1
    (fun σ j => 2 ^ 15 * σ.2.firsts.length + (2 ^ 15 + 1) * j) _ ⟨fun _ => ?_, fun x σ j h => ?_, fun a σ j =>
      calls_lower (Law.calls_mono (calls_tests N _) ((points_length ok.1 _).trans (Nat.le_add_right ..)))⟩)
  rotate_left
  · exact fun _ _ => (Nat.zero_add _).le
  · show Law.Spends _ (lower ((hostM k x σ).via (route N))) _ _
    unfold hostM; rw [Hop.via_map, lower_map]
    refine Law.spends_map.2 (Law.spends_of_calls (calls_lower ((calls_below k x σ.1).resolve_right h)) (by omega) fun r _ l => ?_)
    have := firsts_le σ.2 σ.1.1 σ.1.2.1 x r.1
    simp only; omega
  refine le_trans ?_ (((tools.collides _ _ _ _ Γ Vault.isOra Sum.isRight B).2 u 1 n profile hu).2 rare _ (by positivity) ?_ own)
  swap
  · rintro (z | x) h
    · cases h
    · exact rare_mass (by rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact add_le_add le_rfl hN)
  rw [← on_via (route N) (lazy_route N)]
  refine le_of_le_of_eq ?_ (congrArg (Game.chance · B) (logged_on (ν₂ N) _ _ _ _ Sum.isRight _)).symm
  refine on_le _ (fun _ s t => t.1 = s) (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g a s t r => ?_) B
  · rw [fixed_map (p := Prog.serve _ _ _), avg_map]
    exact avg_logger g _ _ _ fun r _ l' _ => h _ _ _ rfl
  · subst r
    split_ifs
    · rw [fixed_map (p := Prog.via _ _), avg_map]
      exact avg_le_avg fun r _ => h _ _ _ rfl
    · rw [fixed_map (p := Prog.serve _ _ _), avg_map]
      exact avg_logger g _ _ _ fun r _ l' _ => h _ _ _ rfl
  · subst r
    rw [fixed_route, lastAll, fixed_tests _ (fixed_testAll N _), tests, Mch.serve_map, fixed_map, fixed_map, fixed_logged,
      PMF.pure_map, PMF.pure_map]
    simp only [valAt_table, PMF.pure_apply]
    split_ifs with h h'
    exacts [le_rfl, (h' (decide_eq_true (by
      obtain ⟨x, m, w⟩ := of_decide_eq_true h.symm
      exact ⟨⟨.inr x, g (.inr x)⟩, List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem m)), w⟩)).symm).elim, zero_le, le_rfl]
end MoulinMajority.ByteBlame.Finding.Slice
namespace MoulinMajority.ByteBlame.Finding
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Road MoulinMajority.ByteBlame.Finding.Slice
theorem slices : Slices := fun G k ok N α A v M hN hv hM => by
  have P := tools.passes _ _ _ _ _ _ _ _ (wire k α) ByteMove.isOra Vault.isOra (3 * ·)
    (profile_mono (Byte.wire_profile k α) fun _ => by omega)
  have c := Finding.Slice.chance_le N k ok hN _ _ _ (calls M - 2 ^ 3 * (M + 2)) (P.1 ⟨{ pk := fun _ => [] }⟩ A v _ (Count.wire_own_ora k ok A M hM) hv)
    (P.2.1 A _ (Count.wire_own_msgs k ok A M hM)) (by unfold calls; omega)
  have e : calls M - 2 ^ 3 * (M + 2) + 1 * (2 ^ 3 * (M + 2)) = calls M := by unfold calls; omega
  simp only [Gains.under, e, mul_one] at c
  refine ⟨[play (firstM k) (hostM k) (lastAll N) ((wire k α).run A)], 0, ?_, fun g _ => ?_⟩ <;>
    simp only [List.map_singleton, List.sum_singleton, add_zero]
  · have := ofReal_chance (Game.on ν (firstM k) (hostM k) (lastAll N)) ((wire k α).run A)
    rw [play_on] at this
    exact this.symm.trans_le (ENNReal.ofReal_le_ofReal c)
  · rw [(tools.fixes _ _ _ _ _ _ _ ν _ _ _ _).1 g]
    simp only [oddsW, firstM, begin, HiddenStore.first, fixed_map, Place.fixed_sample, avg_map]
    refine avg_le_avg fun x _ => ?_
    simp only [Function.comp_apply]
    refine val_le_rel (fun (τ : Flagged G) (σ : Mach G) => τ.1 = σ) ?_ ?_ _ _ _ rfl
    · rintro a τ _ rfl
      rw [lastAll, fixed_tests _ (fixed_testAll N _), flag]
      split_ifs with h
      exacts [by simp [of_collided h], zero_le]
    · rintro y τ _ F F' rfl h
      rw [hostW, fixed_map, avg_map]
      exact avg_le_avg fun r _ => h _ _ _ rfl
end MoulinMajority.ByteBlame.Finding
