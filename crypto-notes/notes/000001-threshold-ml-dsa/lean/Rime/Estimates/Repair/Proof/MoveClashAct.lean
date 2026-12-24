import Rime.Estimates.Repair.Proof.MoveClashOther
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

theorem leavesG_imp {β : Type} {g : (z : Spot G) → Spot.Ans z} {P P' : β → Prop} {p : Mid T β} (h : LeavesG g P p)
    (i : ∀ b, P b → P' b) : LeavesG g P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v (h v)
    · exact ih _ h
theorem ends_wrap_pure {α : Type} {g : Tab3 T} {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    (a : α) : Ends g (wrap (pure (a, o)) st L) (fun r => Inv g r.2) := fun res hres => by
  have e : res = (a, (o, st), L) := (PMF.mem_support_pure_iff ..).1 hres
  subst e; exact i
theorem ends_calm {α : Type} {g : Tab3 T} {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    {p : Mid T (α × Over G)} (h : LeavesG (gs g) (fun b => Keep5 o b.2) p) : Ends g (wrap p st L) (fun r => Inv g r.2) :=
  ends_wrap h fun _ _ _ q v => i.grow q v
variable (hc : ∀ (g : Tab3 T) p r st, CheckFact g p r st) (hg : ∀ (g : Tab3 T) h w st, GidFact g h w st)
include hc hg
theorem act_inv (g : Tab3 T) {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    (hl : o.lost = false) (x : Call T) : Ends g (wrap (act 1 x o) st L) (fun r => Inv g r.2) := by
  cases x
  case ora z => exact ends_calm i (leaves_map_all fun _ => keep5_refl o)
  case name p =>
    unfold act; dsimp only
    refine ends_wrap_ite (fun hcnd => ?_) (fun _ => ends_wrap_pure i _)
    exact ends_wrap (Q := fun o' => o' = { o with params := some p }) (leaves_map_all fun _ => rfl)
      fun o' st' new e v => e ▸ i.withParams hcnd.1 hcnd.2.1 v
  case start j => exact ends_calm i (leaves_map_all fun _ => keep5_refl o)
  case step m r => exact ends_calm i (leaves_map_all fun _ => keep5_refl o)
  case request n l y => exact ends_calm i (leaves_map_all fun _ => keep5_refl o)
  case bare k y => exact ends_calm i (leaves_map_all fun _ => keep5_refl o)
  case away j y =>
    unfold act; dsimp only
    refine ends_wrap (Q := fun o' => ∀ st' new, Vals g new → Inv g ((o', st'), new ++ L)) (leaves_map_all fun _ => ?_)
      fun o' st' new q v => q st' new v
    intro st' new v
    split
    · rename_i hcnd
      refine i.withAway (fun p' hp' e => ?_) v
      have hr : y.root = some (.inl p') := by
        have h1 := Option.mem_toList.1 hp'
        cases hr : y.root with
        | none => simp [hr] at h1
        | some z => cases z <;> simp_all [Sum.getLeft?]
      exact hcnd.2 p' e hr
    · exact i.grow (keep5_refl o) v
  case give n q ek =>
    refine ends_calm i ?_
    unfold act; dsimp only
    split
    · split
      · split
        · exact leavesG_imp (keep_give _ ..) fun b hb => Keep5.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ hb
        · exact keep5_refl o
      · exact keep_give _ ..
    · exact keep5_refl o
  case recover j r =>
    unfold act; dsimp only
    refine ends_wrap_ite (fun _ => ?_) (fun _ => ends_wrap_pure i _)
    exact checked_inv g i hl r _ (fun gid s' => leaves_map_all fun _ => keep_join _ _ _ _ _) (fun p _ => hc g p r st)
  case publish k r q =>
    unfold act; dsimp only
    refine ends_wrap_ite (fun _ => ?_) (fun _ => ends_wrap_pure i _)
    refine checked_inv g i hl r _ (fun gid s' => ?_) (fun p _ => hc g p r st)
    cases addPair s'.pairs (k, gid, q) with
    | none => exact keep5_refl s'
    | some l => exact leaves_map_all fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  case take k r q l =>
    unfold act; dsimp only
    refine ends_wrap_ite (fun _ => ?_) (fun _ => ends_wrap_pure i _)
    refine checked_inv g i hl r _ (fun gid s' => ?_) (fun p _ => hc g p r st)
    split
    · refine LeavesG.any _ fun e => ?_
      refine LeavesG.any _ fun x => LeavesG.any _ fun y => ?_
      split
      · exact LeavesG.map (leavesG_imp (keep_cover (T := T) (g := gs g) _ k gid q _) fun b hb =>
          Keep5.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ hb)
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact keep5_refl s'
  case reload k r q b =>
    unfold act; dsimp only
    refine ends_wrap_ite (fun _ => ?_) (fun _ => ends_wrap_pure i _)
    refine checked_inv g i hl r _ (fun gid s' => ?_) (fun p _ => hc g p r st)
    split
    · exact keep5_refl s'
    · split
      · cases s'.lids.find? _ with
        | none => exact keep5_refl s'
        | some o' => exact leaves_map_all fun _ => keep_join _ _ _ _ _
      · refine LeavesG.any _ fun xo => ?_
        cases xo with
        | none => exact keep5_refl s'
        | some x => exact leaves_map_all fun _ => keep_join _ _ _ _ _
  case other h w y => exact other_inv g i h w y (hg g h w st)
omit hc hg in
theorem checkFact (g : Tab3 T) (p : Description G) (r : RecoveryData G) (st : Still.State T) : CheckFact g p r st :=
  check_step g (.inr 0) p r st
omit hc hg in
theorem gidFact (g : Tab3 T) (h : Home G) (w : Abroad G) (st : Still.State T) : GidFact g h w st := by
  refine ⟨noDraw_text_gid h w st, text_state g h _ st, fun z V pub e => ?_⟩
  subst e
  obtain ⟨-, ev, -, m1, m2⟩ := gid_step g h z V pub st
  exact ⟨ev, m1, m2⟩
omit hc hg in
theorem step_inv (g : Tab3 T) (x : Call T) (s : St' T) (i : Inv g s) : Ends g (hostL x s) (Inv g ·.2) := by
  cases hx : x.isOra
  · obtain ⟨⟨o, st⟩, L⟩ := s
    have e : hostL x ((o, st), L) = wrap (if o.lost then (·, o) <$> refused x else act 1 x o) st L := by
      unfold hostL wrap; rw [if_neg (by simp [hx])]; rfl
    rw [e]
    cases hl : o.lost
    · rw [if_neg (by simp)]
      exact act_inv checkFact gidFact g i hl x
    · rw [if_pos rfl]; exact lost_inv g x o st L i
  · cases x <;> simp [Call.isOra] at hx
    exact ora_inv g _ s i
omit hc hg in
theorem first_inv (g : Tab3 T) (c : Win) : Ends g (firstL T c) (Inv g ·.2) := by
  intro r hr
  unfold firstL at hr
  rw [fixed_map, PMF.support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨h1, new, e, v⟩ := logged_support g watch hr'
  have ef : flatFirst 1 T c = (fun y => (y.1, (⟨y.1, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩ : Over G),
      y.2)) <$> second (seedFirst T c) := rfl
  rw [ef] at h1
  erw [fixed_map, PMF.support_map] at h1
  obtain ⟨y, -, hy⟩ := h1
  show Inv g ((r'.1.2.1, r'.1.2.2), r'.2)
  rw [← hy, e, List.append_nil]
  refine ⟨v, fun _ => rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun h => ?_⟩
  cases h
end Rime.Estimates.Repair.Moves.Clash
