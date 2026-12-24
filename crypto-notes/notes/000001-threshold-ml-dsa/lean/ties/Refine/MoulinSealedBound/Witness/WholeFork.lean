import Refine.MoulinSealedBound.Witness.Forks
import Refine.MoulinSealedBound.Witness.Run
/-! # A run on the code with a fork -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Fork
open MoulinMajority.ByteMove.Run (Tri Sit zeros)
section
variable {Q β γ : Type} {R : Q → Type} (ok : (x : Q) → R x → Prop)
def Ends (Φ : β → Prop) : Prog Q R β → Prop
  | .ret a => Φ a | .draw _ k => ∀ b, Ends Φ (k b) | .ask x k => ∀ y, ok x y → Ends Φ (k y)
variable {ok}
theorem Ends.bind {Φ : β → Prop} {Ψ : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Ends ok Φ p) (k : ∀ a, Φ a → Ends ok Ψ (f a)) : Ends ok Ψ (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun y u => ih y (h y u)
theorem Ends.triv (p : Prog Q R β) : Ends ok (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q g ih => exact ih
  | ask x g ih => exact fun y _ => ih y
theorem Ends.each {Φ : β → Prop} : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (∀ i, Ends ok Φ (f i)) → Ends ok (fun v => ∀ i, Φ (v i)) (each n f)
  | 0, _, _ => fun i => i.elim0
  | n + 1, f, h => (h 0).bind fun a u => (Ends.each n _ fun i => h i.succ).bind fun v w => Fin.cases u w
theorem Ends.mapM {Φ : β → Prop} (f : γ → Prog Q R β) (h : ∀ a, Ends ok Φ (f a)) : ∀ l : List γ, Ends ok (fun v => ∀ b ∈ v, Φ b) (l.mapM f)
  | [] => fun _ m => nomatch m
  | a :: l => by
    rw [List.mapM_cons]
    exact (h a).bind fun b u => (Ends.mapM f h l).bind fun v w => List.forall_mem_cons.2 ⟨u, w⟩
end
/-- Some program of the attacker leads from w₀ to w. -/
def Reach {N : Setting G V} (X : Tables) (w₀ w : World N) : Prop := ∃ p : Prog (Call G V) Call.Reply Unit, ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p w₀).support
theorem Reach.next {N : Setting G V} {X : Tables} {w₀ w : World N} (h : Reach X w₀ w) (x) : Reach X w₀ (World.move X x w).2 := by
  obtain ⟨p, h⟩ := h
  refine ⟨p >>= fun _ => .ask x fun _ => .ret (), ?_⟩
  induction p generalizing w₀ with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 h; exact (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw q k ih => obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (PMF.mem_support_bind_iff ..).2 ⟨b, mb, ih b m⟩
  | ask y k ih => obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (PMF.mem_support_bind_iff ..).2 ⟨b, mb, ih _ m⟩
theorem ends_sound {N : Setting G V} {X : Tables} {w₀ : World N} {ok} {Φ : α → Prop} (all : ∀ w, Reach X w₀ w → ∀ x, ok x (World.move X x w).1)
    (p : Prog (Call G V) Call.Reply α) : Ends ok Φ p → ∀ w, Reach X w₀ w → ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, Φ z.1 := by
  induction p with
  | ret a => intro h w _ z m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro h w r z m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) w r z m
  | ask x k ih =>
    intro h w r z m; obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb; exact ih _ (h _ (all w r x)) _ (r.next x) z m
theorem octets_marked (N : Setting G V) (X : Tables) (store : Store G) (d : Bench G V) p (e : Seat G) y u z
    (hz : feeds N X store d p e (.reply y) = some z) (hu : z.1.1 = .octets u) : ∃ rid, z.1.2 = some (e.t, rid, e.age) := by
  unfold feeds at hz
  dsimp only at hz
  split at hz
  · obtain ⟨⟨r, s⟩, hz⟩ := after_some hz
    dsimp only at hz
    split at hz <;> cases hz
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · rename_i a; exfalso; revert hu; dsimp only; unfold heard; split
      · rename_i b; cases (Finset.filter (fun x => G.point x = b.val) (G.members N.home)).min <;> simp [Option.elim]
      · simp
  all_goals first | (rename_i h; cases h; done) | (cases hz; cases hu)
def quiet : (x : Call G V) → x.Reply → Prop
  | .step _ _ (.inr (.feed _ (.reply _))), r => ∀ u m, r ≠ some (.octets u, m)
  | _, _ => True
theorem calls_quiet key task B W r : Ends quiet (fun e => ∀ j u, e.1.getD 0 0 j ≠ .octets u) (calls key task B W r) := by
  unfold calls
  refine (Ends.triv _).bind fun _ _ => (Ends.mapM (Φ := fun v => ∀ j u, v j ≠ .octets u) _ (fun n => ?_) _).bind fun a ha =>
    (Ends.triv _).bind fun _ _ => (Ends.triv _).bind fun s _ => (Ends.triv _).bind fun b _ => ?_
  · refine Ends.each (Φ := fun v : Word Tri => ∀ u, v ≠ .octets u) _ _ fun i y h u => ?_
    rcases y with _ | ⟨a, m⟩
    · exact nofun
    · exact fun e => h u m (by cases e; rfl)
  · rw [map_eq_pure_bind]
    refine (Ends.triv _).bind fun σ _ j u => ?_
    rcases a with _ | ⟨v, a⟩
    · exact nofun
    · exact ha v (.head _) j u
/-- A step changes at most one process. -/
theorem step_one (N : Setting G V) (X : Tables) i store (d : Bench G V) x z (h : step N X i store d x = some z) : ∃ q, ∀ p ≠ q, z.2.procs p = d.procs p := by
  rcases x with c | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
  · cases c <;> (cases h; exact ⟨0, fun _ _ => rfl⟩)
  · refine ⟨p, fun q ne => ?_⟩
    unfold step opens at h; dsimp only at h
    split at h
    · obtain ⟨a, h⟩ := after_some h; split at h
      · cases h
      · obtain ⟨b, h⟩ := after_some h; obtain ⟨c, h⟩ := after_some h
        split at h
        · split at h
          · cases h
          · obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact update_of_ne ne ..
        · cases h; rfl
    · cases h; rfl
  · refine ⟨p', fun q ne => ?_⟩
    cases h; dsimp only; split
    · exact update_of_ne ne ..
    · rfl
  · refine ⟨p, fun q ne => ?_⟩
    simp only [step] at h
    cases c : d.procs p with
    | none => rw [c] at h; cases h; rfl
    | some e => rw [c] at h; exact (others_stay N X store d p q ne e y h).2
def Few {N : Setting G V} (w : World N) : Prop := ∀ i, ∃ b, ∀ p ≥ b, (w.bench i).procs p = none
theorem few_move {N : Setting G V} (X : Tables) (w : World N) (h : Few w) (x) : Few (World.move X x w).2 := by
  rcases x with z | f | ⟨i, run, x⟩
  · exact h
  · exact h
  · simp only [World.move]; split
    · split
      · rename_i y e; obtain ⟨q, u⟩ := step_one N X i _ _ x y e
        intro j; obtain ⟨b, v⟩ := h j
        by_cases c : j = i
        · subst c; exact ⟨max b (q + 1), fun p m => by simp only [update_self]; rw [u p (by omega)]; exact v p (by omega)⟩
        · exact ⟨b, by simpa only [update_of_ne c] using v⟩
      · exact h
    · exact h
theorem Reach.few {N : Setting G V} {X : Tables} {w₀ w : World N} (h : Reach X w₀ w) (f : Few w₀) : Few w := by
  obtain ⟨p, h⟩ := h
  induction p generalizing w₀ with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 h; exact f
  | draw q k ih => obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b f m
  | ask y k ih => obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; cases (PMF.mem_support_pure_iff ..).1 mb; exact ih _ (few_move X _ f y) m
theorem Reach.ok (same_words : Says) {N : Setting G V} {X : Tables} (hN : Suits N) (hK : Refine.Moulin.Sized X.K) {y} (my : y ∈ (fixed (table X) (onBytes N).setup).support) {w : World N}
    (h : Reach X ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ w) :
    ∀ i run x u t rid n notes, .step i run x (u, some (t, rid, n)) notes ∈ w.log.events → t.Ok := by
  obtain ⟨p, mw⟩ := h
  have same := same_words G V Unit N X (fun x => x.law.support_nonempty.some) (fun _ => p) hN hK y my
  obtain ⟨z, mz, ez⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ (PMF.mem_support_map_iff ..).2 ⟨((), w), mw, rfl⟩ :)
  have good := setup_good (N := N) _ y (fixed_setup (N := N) _ ▸ my)
  have first : Sealed.OnBytes.Sound (asRead (⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, ()⟩ : Config (onBytes N))) := ⟨fun j v => by
      obtain ⟨k, v, e⟩ := List.mem_map.1 ((asRead_bad ..).1 v); cases e; exact mem_toList.1 v,
    fun i p a (v : (y.2.1 i).2.procs p = some a) => (by rw [(good i).1] at v; cases v), fun _ _ _ _ _ _ _ _ v => by simp [asRead] at v⟩
  have s := sound_serve hN.laid.ok _ _ _ first z mz
  have el : (asRead z.2).log = w.log := congrArg (·.2.1) ez
  exact el ▸ s.2.2
theorem tri_signers (t : MoulinMajority.Task Tri) (h : t.Ok) (i : Sit) : i ∈ t.signers \ Tri.corrupt := by
  have T : 3 ≤ Tri.threshold t.committee := ((tri_laid.ok.2 _).2.2.resolve_left (h.2.1.mono h.1).ne_empty).1
  have three : Fintype.card (Party Tri) = 3 := rfl
  have all : t.parties = univ := (card_eq_iff_eq_univ _).1 (le_antisymm (card_le_univ _) (three ▸ T.trans h.2.2.1))
  refine mem_sdiff.2 ⟨?_, by rw [show Tri.corrupt = ∅ from rfl]; simp⟩
  unfold Task.signers; split
  · rename_i S key a k w
    have := h.2.2.2.2.2.2
    have c : #S ≤ 3 := three ▸ card_le_univ S
    simp only [Task.f, Setup.f] at this
    omega
  · rw [all]; exact mem_univ _
theorem loud_call {N : Setting G V} {X : Tables} {w : World N} (x : Call G V) (h : ¬ quiet x (World.move X x w).1) : ∃ i p m e z u,
    Short (G := G) (V := V) (.inr (.feed p (.reply m))) ∧ ¬ w.log.Corrupt i ∧ (w.bench i).procs p = some e ∧ feeds N X (w.store i) (w.bench i) p e (.reply m) = some z ∧ z.1.1 = .octets u := by
  rcases x with z | f | ⟨i, run, c | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, m | _ | _ | _ | _⟩⟩
  all_goals first | exact (h trivial).elim | skip
  have h' : ∃ u k, (World.move X (.step i run (.inr (.feed p (.reply m)))) w).1 = some (.octets u, k) := by
    by_contra no; exact h fun u k e => no ⟨u, k, e⟩
  obtain ⟨u, k, h'⟩ := h'
  simp only [World.move] at h'
  split at h'
  swap; · cases h'
  rename_i c
  split at h'
  swap; · cases h'
  rename_i z hz
  have ez : z.1 = (.octets u, k) := Option.some.inj h'
  simp only [step] at hz
  cases q : (w.bench i).procs p with
  | none => rw [q] at hz; cases hz; cases ez
  | some e => rw [q] at hz; exact ⟨i, p, m, e, z, u, c.1, c.2.1, q, hz, congrArg Prod.fst ez⟩
theorem Reach.whole (same_words : Says) {N : Setting G V} {X : Tables} (hN : Suits N) (hK : Refine.Moulin.Sized X.K) {y} (my : y ∈ (fixed (table X) (onBytes N).setup).support) {w : World N}
    (h : Reach X ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ w) : w.broke = false := by
  obtain ⟨p, mw⟩ := h
  have same := same_words G V Unit N X (fun x => x.law.support_nonempty.some) (fun _ => p) hN hK y my
  obtain ⟨z, mz, ez⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ (PMF.mem_support_map_iff ..).2 ⟨((), w), mw, rfl⟩ :)
  exact (congrArg (·.2.2) ez).symm
theorem whole_of (words' : Says) (signs : SignsOnCode) : WholeFork := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, -, y, my, e, me, -, words, -⟩ := signs wide
  suffices ∃ w : World N, Reach X ⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ w ∧ w.broke = false ∧ ¬ Forked N.form w.log fun _ => 0 from
    let ⟨w, ⟨p, a⟩, b⟩ := this; ⟨Tri, N, X, hN, hK, y, my, p, w, a, b⟩
  have c0 : (Tri.corrupt.toList.map .corrupt : List (Event (layered N.form))) = [] := by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  rw [← c0] at me
  have OK := fun w => Reach.ok words' hN hK my (w := w)
  have WH := fun w => Reach.whole words' hN hK my (w := w)
  have few₀ : Few (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) := fun _ => ⟨0, fun _ _ => rfl⟩
  generalize hw₀ : (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) = w₀ at me OK WH few₀ ⊢
  have start : Reach X w₀ w₀ := ⟨.ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩
  have loud : ¬ ∀ w, Reach X w₀ w → ∀ x, quiet x (World.move X x w).1 := fun all => by
    obtain ⟨u, h⟩ := words 0 (by norm_num) ⟨0, by decide⟩
    exact ends_sound all _ (calls_quiet key task B W r) w₀ start e me _ _ h
  simp only [not_forall] at loud
  obtain ⟨w, rw', x, loud⟩ := loud
  obtain ⟨i, p, m, s, z, u, short, honest, hp, hz, hu⟩ := loud_call x loud
  obtain ⟨rid, mark⟩ := octets_marked N X _ _ p s m u z hz hu
  obtain ⟨b, free⟩ := rw'.few few₀ i
  have ok : s.t.Ok := by
    refine OK _ (rw'.next (.step i 0 (.inr (.feed p (.reply m))))) i 0 (.inr (.copy 0 0)) z.1.1 s.t rid s.age [] ?_
    have : step N X i (w.store i) (w.bench i) (.inr (.feed p (.reply m))) = some z := by simp only [step, hp, Option.elim]; exact hz
    simp only [World.move]; rw [if_pos ⟨short, honest, by simp⟩, this]
    simp only [Log.add, ← mark]; exact .head _
  have reach := ((rw'.next (.step i 0 (.inr (.copy p (max b (p + 1)))))).next (.step i 0 (.inr (.feed p (.reply m))))).next (.step i 0 (.inr (.feed (max b (p + 1)) (.reply m))))
  exact ⟨_, reach, WH _ reach, (replays Tri Unit N X i p (max b (p + 1)) (by omega)).1 w 0 s (.reply m) z s.t rid s.age hp (free _ (le_max_left ..)) hz mark honest
    (tri_signers _ ok i) short short⟩
end Fork
end Refine.MoulinSealedBound
