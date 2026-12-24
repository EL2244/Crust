import Rime.Estimates.Repair.Proof.MoveClashLog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

theorem ends_mid {x : Call T} {p : Mid T (x.Reply × Over G)} {g : Tab3 T} {st : Still.State T} {L : Seen (V3 T)}
    {Q : Over G → Prop} (h : LeavesG (gs g) (fun b => Q b.2) p)
    (hq : ∀ o' st' new, Q o' → Vals g new → Inv g ((o', st'), new ++ L)) :
    Ends g ((fun r => (r.1.1, r.1.2, r.2)) <$> (((fun r : (x.Reply × Over G) × Still.State T => (r.1.1, r.1.2, r.2)) <$>
      p.serve down st).serve (logger watch) L)) (fun r => Inv g r.2) := by
  intro r hr
  rw [fixed_map, PMF.support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨h1, new, e, v⟩ := logged_support g watch hr'
  rw [fixed_map, PMF.support_map] at h1
  obtain ⟨r'', hr'', e2⟩ := h1
  have q := h.support g (fun _ => rfl) st r'' hr''
  show Inv g ((r'.1.2.1, r'.1.2.2), r'.2)
  rw [← e2, e]; exact hq _ _ _ q v
theorem keep5_refl (o : Over G) : Keep5 o o := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ora_inv (g : Tab3 T) (z : Ora T) (s : St' T) (i : Inv g s) : Ends g (hostL (.ora z) s) (Inv g ·.2) := by
  intro r hr
  have e : hostL (T := T) (.ora z) s = .ask (.inr (.inl z)) fun y => .ret (y, s) := by
    show (fun r => (r.1, r.2, s.2)) <$> Law.nest (moves 1 T).host down (Call.ora z) s.1 = _
    exact (congrArg _ (host_ora z s.1)).trans rfl
  rw [e] at hr
  have e' : r = (g (.inr (.inl z)), s) := (PMF.mem_support_pure_iff ..).1 hr
  rw [e']; exact i
theorem lost_inv (g : Tab3 T) (x : Call T) (o : Over G) (st : Still.State T) (L : Seen (V3 T)) (i : Inv g ((o, st), L)) :
    Ends g ((fun r => (r.1.1, r.1.2, r.2)) <$> (((fun r : (x.Reply × Over G) × Still.State T => (r.1.1, r.1.2, r.2)) <$>
      ((·, o) <$> refused x).serve down st).serve (logger watch) L)) (fun r => Inv g r.2) :=
  ends_mid (Q := (· = o)) (leaves_lost g x o) fun o' _ _ e v => by subst e; exact i.grow (keep5_refl _) v
end Rime.Estimates.Repair.Moves.Clash
