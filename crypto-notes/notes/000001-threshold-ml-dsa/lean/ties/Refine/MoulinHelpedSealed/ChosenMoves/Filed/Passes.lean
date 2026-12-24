import Refine.MoulinHelpedSealed.ChosenMoves.Filed.PassesStatement
import Refine.MoulinHelpedSealed.ChosenMoves.Filed.RunsProof
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileCaller
/-! # The caller passes the run on the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Filed
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (seed one plot ageAt pk fixed_through s0)
open MoulinHelped.Sessions (types)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros trio_on0)
open Refine.Helped (Tables)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (funs)
open Three


/-- The calls as asks, with one report for approvals. -/
def asking (report : Bytes) : List (Sit × (Command (types Tri Unit) ⊕ Bid)) → Prog (Ask Tri) Ask.Reply Unit
  | [] => .ret ()
  | (i, .inl (.sign r)) :: l => .ask (.approve i 0 r roster report) fun _ => asking report l
  | (i, x) :: l => .ask (.call (.step i 0 x)) fun _ => asking report l
variable (X : Tables) (report : Bytes)
def through (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (s : Making.Filed.Notes) : Prog (Call Tri) Call.Reply (Unit × Making.Filed.Notes) :=
  (((asking report l).via (offer X.K)).serve (Making.Filed.serve false) s).via (lower X.K)
/-- The notes hold the stores of the record. -/
def Holding (s : Making.Filed.Notes) (w : World X.K Tri) : Prop :=
  ∀ z : Bytes × KeyInfo × Bytes, (∃ j run x y n, .step j run x y n ∈ w.log.events ∧ y.stored = some z.2.1 ∧ y.name = z.1 ∧ y.about = z.2.2) → z ∈ s.seen
variable {X report}
theorem passed_on {key : KeyInfo} (br : Sealed.OnBytes.ChosenMoves.Making.Brief [report, roster]) (hz : Making.Filed.Holds report (zeros 64) key)
    (co : cohortIn report = List.ofFn (X.hashOf "cohort" [roster])) (l' l) : ∀ (s : Making.Filed.Notes) (w w' : World X.K Tri), Holding X s w →
      (∀ x ∈ l, Short x.2 ∧ joining x.2 = none ∧ ∀ r, x.2 = .inl (.sign r) → r.msg = 255 :: List.ofFn (X.hashOf "holds" [report]) ∧ (zeros 64, key, roster) ∈ s.seen) →
      ((), w') ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) w).support →
      ∃ s', Holding X s' w' ∧ lawWith (fun x w => .pure (World.move X x w)) (through X report (l ++ l') s) w = lawWith (fun x w => .pure (World.move X x w)) (through X report l' s') w' := by
  induction l with
  | nil => intro s w w' h _ m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨s, h, rfl⟩
  | cons x l ih =>
    intro s w w' h v m
    obtain ⟨i, b⟩ := x
    obtain ⟨sh, z₀, a₀⟩ := v _ (.head _)
    rw [calling, lawWith, PMF.pure_bind] at m
    have go (fl) : ∃ s', Holding X s' w' ∧ lawWith (fun x w => .pure (World.move X x w)) ((Making.Filed.stepping (K := X.K) i 0 b { s with filed := fl } >>= fun r =>
        ((asking report (l ++ l')).via (offer X.K)).serve (Making.Filed.serve false) r.2).via (lower X.K)) w = lawWith (fun x w => .pure (World.move X x w)) (through X report l' s') w' := by
      let r := World.move X (.step i 0 b) w
      obtain ⟨s', h', e⟩ := ih { s with seen := ((r.1.map (·, ([] : List (Note (types Tri Unit))))).bind fun z => z.1.stored.map (z.1.name, ·, z.1.about)).toList ++ s.seen, filed := fl } r.2 w'
        (fun z ⟨j, run, x, y, n, ev, a, c, d⟩ => by
          refine List.mem_append.2 ?_
          revert ev
          simp only [r, World.move]
          split_ifs
          swap; · exact fun ev => .inr (h z ⟨j, run, x, y, n, ev, a, c, d⟩)
          split
          swap; · exact fun ev => .inr (h z ⟨j, run, x, y, n, ev, a, c, d⟩)
          intro ev
          rcases List.mem_cons.1 ev with ev | ev
          · cases ev; obtain ⟨z₁, z₂, z₃⟩ := z; dsimp only at a c d; subst c d; exact .inl (by simp [a])
          · exact .inr (h z ⟨j, run, x, y, n, ev, a, c, d⟩))
        (fun x m => ⟨(v x (.tail _ m)).1, (v x (.tail _ m)).2.1, fun r u => ((v x (.tail _ m)).2.2 r u).imp_right (List.mem_append_right _)⟩) m
      exact ⟨s', h', (PMF.pure_bind ..).trans e⟩
    have plain (n' : ∀ r, b ≠ .inl (.sign r)) : Making.Filed.serve false (.move (.step i 0 b)) s = Making.Filed.stepping (K := X.K) i 0 b s := if_neg (by dsimp only at z₀; rw [z₀]; simp [n'])
    have pass (n' : ∀ r, b ≠ .inl (.sign r)) (e : asking report ((i, b) :: (l ++ l')) = .ask (.call (.step i 0 b)) fun _ => asking report (l ++ l')) :
        ∃ s', Holding X s' w' ∧ lawWith (fun x w => .pure (World.move X x w)) (through X report ((i, b) :: (l ++ l')) s) w = lawWith (fun x w => .pure (World.move X x w)) (through X report l' s') w' := by
      obtain ⟨s', e₂, e₃⟩ := go s.filed
      refine ⟨s', e₂, Eq.trans ?_ e₃⟩
      rw [through, e]
      show lawWith _ (Prog.via _ (Prog.serve _ (offer X.K (.call (.step i 0 b)) >>= _) s)) w = _
      rw [offer, if_pos sh]
      show lawWith _ (Prog.via _ (Making.Filed.serve false (.move (.step i 0 b)) s >>= _)) w = _
      rw [plain n']; rfl
    rcases b with (r | r | r | r) | b
    case inl.sign =>
      obtain ⟨s', e₂, e₃⟩ := go ((r.msg, roster, report) :: s.filed)
      refine ⟨s', e₂, Eq.trans ?_ e₃⟩
      show lawWith _ (Prog.via _ (Making.Filed.serve false (.approve i 0 r roster report) s >>= _)) w = _
      rw [Making.Filed.serve, LawfulMonad.bind_assoc]
      refine (PMF.pure_bind ..).trans ?_
      refine (PMF.pure_bind ..).trans ?_
      show lawWith _ (Prog.via _ ((if _ then _ else _) >>= _)) w = _
      rw [if_pos ⟨by simp, br, (a₀ r rfl).1, co, _, (a₀ r rfl).2, rfl, hz⟩]; rfl
    all_goals exact pass nofun rfl
theorem no_plain (report : Bytes) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (h : ∀ x ∈ l, ∀ p k y, x.2 ≠ .inr (.feed p (.sign k y))) : Law.Calls plainAsk (asking report l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    have ih := ih fun x m => h x (.tail _ m)
    have h0 := h x (.head _)
    obtain ⟨i, (r | r | r | r) | (_ | _ | ⟨p, _ | _ | _ | ⟨k, y⟩ | _⟩ | _)⟩ := x
    all_goals first | exact (h0 _ _ _ rfl).elim | exact ⟨0, by simp [plainAsk], fun _ => ih⟩ | (simp only [asking, Law.Calls, plainAsk]; simpa using ih) | (constructor <;> first | simp [plainAsk] | exact fun _ => ih)
set_option exponentiation.threshold 2100 in
theorem passes_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Passes := fun wide => by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Sealed.OnBytes.Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨l₀, l, a, b, h⟩ := Filing.runs_split ok ok'
  obtain ⟨h₀, h⟩ := h 0
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tbl S.g S.T U.T 0
  have s₀ (x) (m : x ∈ l₀) : Short x.2 := let ⟨n, u, v⟩ := a x m; v ▸ bid_short S n x.1 u
  have s (x) (m : x ∈ l) : Short x.2 := let ⟨_, u, v⟩ := b x m; v ▸ (file_short wide ok.home u x.1).1
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₇⟩ := h.ends ok' ok.home
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits Tri (tablesAt o).K := ⟨Keys.tri_laid, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  obtain ⟨At, Mv, l₁, l₂, hp⟩ := parts_at us mk mv hT (spareAt o) seed 0 0
  have fo := follows_told (o := o) wp l₁ l₂ (fun i n k m => (hp i n k m).1) (fun i n k m => (hp i n k m).2)
  obtain ⟨w₀, mw₀, rel₀⟩ := fo l₀ s₀ ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩
    fun t => t.elim (fun ⟨i, _, x, u, y, v, _, w⟩ => w ((h₀.clear.made i x u).trans (h₀.clear.made i y v).symm)) h₀.clear.whole
  obtain ⟨w, mw, rel⟩ := fo l s w₀ _ rel₀ fun t => t.elim e₄ e₀
  have valid : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Box.Ora.a S.key.rho))) Filing.note (Sealed.OnBytes.Run.Later.signature S.key)) = .pure True :=
    ok.table ▸ Sealed.OnBytes.Run.Later.valid S.key Filing.note
  have lg : w.log = viewed (told o l (told o l₀ start)) := rel.log
  have lg₀ : w₀.log = viewed (told o l₀ start) := rel₀.log
  have nt : (255 :: List.ofFn ((tablesAt o).hashOf "holds" [Filing.reported S.key]) : Bytes) = Filing.note := by
    rw [show (tablesAt o).hashOf "holds" [Filing.reported S.key] = (0 : Dig) from Filing.holds_zero _, ← zeros_eq]; rfl
  have short : (Filing.reported S.key).length < 2 ^ 64 := (Filing.reported_short S.key).trans (by norm_num)
  have br : Sealed.OnBytes.ChosenMoves.Making.Brief [Filing.reported S.key, roster] :=
    ⟨by simp, List.forall_mem_cons.2 ⟨short, List.forall_mem_singleton.2 (by rw [lists_roster.2.1, trio_on0]; decide)⟩⟩
  have co : cohortIn (Filing.reported S.key) = List.ofFn ((tablesAt o).hashOf "cohort" [roster]) := by
    rw [show (tablesAt o).hashOf "cohort" [roster] = (0 : Dig) from cohort_zero _, ← zeros_eq, cohortIn, Filing.reported, reportOn,
      MoulinHelped.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
  have first (x) (m : x ∈ l₀) : joining x.2 = none ∧ ∀ r, x.2 ≠ .inl (.sign r) := by
    obtain ⟨n, -, e⟩ := a x m
    rw [e]; unfold bid; split_ifs <;> exact ⟨rfl, nofun⟩
  obtain ⟨n₁, g₁, -⟩ := Filing.offered (key := S.key) o br ⟨_, _, _, rfl⟩ co [] l₀ {} start ⟨fun _ => ⟨nofun, fun ⟨_, _, _, _, _, u, _⟩ => nomatch u⟩,
    fun ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => (by cases a <;> cases e), fun _ _ u => nomatch u⟩ fun x m => ⟨(first x m).1, fun r u => ((first x m).2 r u).elim⟩
  have onward := passed_on (X := tablesAt o) (key := S.key) br ⟨_, _, _, rfl⟩ co
  obtain ⟨t₁, h₁, c₁⟩ := onward (l ++ []) l₀ {} _ w₀ (fun _ ⟨_, _, _, _, _, u, _⟩ => nomatch u) (fun x m => ⟨s₀ x m, (first x m).1, fun r u => ((first x m).2 r u).elim⟩) mw₀
  have kept : (zeros 64, S.key, roster) ∈ t₁.seen := by
    obtain ⟨r, e⟩ := (h₀.desk s0).named
    obtain ⟨j, run, x, y, n, ev, p⟩ := (g₁.1 _).1 (g₁.2.2 s0 (zeros 64, S.key, roster) (by rw [h₀.clear.kept, Signing.keptOf, e]; exact .head _))
    exact h₁ _ ⟨j, run, _, y, n, by rw [lg₀]; exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, ev, rfl⟩, rfl⟩, p⟩
  obtain ⟨t₂, -, c₂⟩ := onward [] l t₁ w₀ w h₁ (fun x m => ⟨s x m, by
    obtain ⟨n, -, e⟩ := b x m
    rw [e]; unfold Filing.moveAt; split_ifs
    exacts [⟨rfl, nofun⟩, ⟨rfl, fun r u => by cases u; exact ⟨nt.symm, kept⟩⟩, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩]⟩) mw
  refine ⟨Tri, tablesAt o, fun _ => asking (Filing.reported S.key) (l₀ ++ (l ++ [])), S.key, Filing.reported S.key, one, Sealed.OnBytes.Run.Later.signature S.key, seed, 0, fun _ => no_plain _ _ (fun x m p k y => (List.mem_append.1 m).elim (fun m => by
      obtain ⟨n, -, e⟩ := a x m
      rw [e]; unfold bid; split_ifs <;> nofun) fun m => by
      obtain ⟨n, u, e⟩ := b x (by simpa using m)
      exact e ▸ (file_short wide ok.home u x.1).2 p k y), hT,
    fun _ => (by decide : 0 < 2), rfl, ?_⟩
  dsimp only
  rw [nt]
  refine ⟨((), w), ?_, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ e₃, lg ▸ e₅, ?_, valid⟩
  · have fst {β : Type} (p : Prog (Call Tri) Call.Reply (Unit × β)) : ∀ (u : World kem Tri) (y : (Unit × β) × World kem Tri), y ∈ (lawWith (fun x w => .pure (World.move (tablesAt o) x w)) p u).support →
        ((), y.2) ∈ (lawWith (fun x w => .pure (World.move (tablesAt o) x w)) (Prod.fst <$> p) u).support := by
      induction p with
      | ret a => intro u y m; cases (PMF.mem_support_pure_iff ..).1 m; exact (PMF.mem_support_pure_iff ..).2 rfl
      | draw q k ih => intro u y m; obtain ⟨z, a, c⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (PMF.mem_support_bind_iff ..).2 ⟨z, a, ih z u y c⟩
      | ask x k ih => intro u y m; obtain ⟨z, a, c⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (PMF.mem_support_bind_iff ..).2 ⟨z, a, ih _ _ y c⟩
    rw [behind, Hop.via_map]
    exact fst _ _ (((), t₂), w) (by rw [show Prog.via _ _ = through (tablesAt o) (Filing.reported S.key) (l₀ ++ (l ++ [])) {} from rfl, c₁, c₂]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  · show Yields S.g w.log _ _ _ _ _
    rw [lg]; exact (congrArg (Yields · _ _ _ _ _ _) ok.table).mpr e₇
theorem passes : Passes := passes_of wishes using_holds making_holds moving_holds
end Refine.MoulinHelpedSealed.ChosenMoves.Filed
