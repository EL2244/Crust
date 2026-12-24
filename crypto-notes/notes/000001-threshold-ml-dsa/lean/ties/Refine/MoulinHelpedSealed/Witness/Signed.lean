import Refine.MoulinHelpedSealed.Witness.Again
import Refine.MoulinHelpedSealed.WitnessForks
/-! # Forks on the run that signs -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Fork
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros)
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
theorem Ends.each : ∀ (n : ℕ) {Φ : Fin n → β → Prop} (f : Fin n → Prog Q R β), (∀ i, Ends ok (Φ i) (f i)) → Ends ok (fun v => ∀ i, Φ i (v i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, Φ, _, h => (h 0).bind fun _ u => (Ends.each n (Φ := fun i => Φ i.succ) _ fun i => h i.succ).bind fun _ w => Fin.cases u w
theorem Ends.mapM {Φ : β → Prop} (f : γ → Prog Q R β) (h : ∀ a, Ends ok Φ (f a)) : ∀ l : List γ, Ends ok (fun v => ∀ b ∈ v, Φ b) (l.mapM f)
  | [] => fun _ m => nomatch m
  | a :: l => by
    rw [List.mapM_cons]
    exact (h a).bind fun b u => (Ends.mapM f h l).bind fun v w => List.forall_mem_cons.2 ⟨u, w⟩
end
theorem octets_marked (N : Setting G V) (X : Tables) i (store : Store G) (d : Bench G V) p (e : Seat G) y u z
    (hz : feeds N X i store d p e (.reply y) = some z) (hu : z.1.1 = .octets u) : ∃ rid, z.1.2 = some (e.t, rid, e.age) := by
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
  all_goals first | (cases hz; cases hu) | (rename_i h; cases h)
def quiet (j : Party G) : (x : Call G V) → x.Reply → Prop
  | .step i _ (.inr (.feed _ (.reply _))), r => i = j → ∀ u m, r ≠ some (.octets u, m)
  | _, _ => True
theorem quiet_of_bare {N : Setting G V} {X : Tables} {w : World N} {j} (x : Call G V) (b : Bare j (World.move X x w).2.log) : quiet j x (World.move X x w).1 := by
  rcases x with z | f | ⟨i, run, c | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, m | _ | _ | _ | _⟩⟩
  all_goals first | exact trivial | skip
  rintro rfl u k h'
  simp only [World.move] at h' b
  split at h'
  swap; · cases h'
  rename_i c
  rw [if_pos c] at b
  split at h'
  swap; · cases h'
  rename_i z hz
  rw [hz] at b
  have ez : z.1 = (.octets u, k) := Option.some.inj h'
  simp only [step] at hz
  cases q : (w.bench i).procs p with
  | none => rw [q] at hz; cases hz; cases ez
  | some e =>
    rw [q] at hz
    obtain ⟨rid, mark⟩ := octets_marked N X i _ _ p e m u z hz (congrArg Prod.fst ez)
    exact b run (.inr (.copy 0 0)) z.1.1 _ [] (by rw [← mark]; exact .head _)
theorem bare_back {N : Setting G V} {X : Tables} {j} (p : Prog (Call G V) Call.Reply α) (w : World N) :
    ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, Bare j z.2.log → Bare j w.log := fun z m b run x u k l v =>
  b run x u k l (law_inv (fun w' => .step j run x (u, some k) l ∈ w'.log.events) (fun w' y h => by
    rcases y with _ | _ | ⟨i, r, y⟩
    · exact h
    · exact h
    simp only [World.move]; split
    · split
      exacts [.tail _ h, h]
    · exact h) p w v z m)
theorem ends_bare {N : Setting G V} {X : Tables} {j} {Φ : α → Prop} (p : Prog (Call G V) Call.Reply α) : Ends (quiet j) Φ p → ∀ w : World N,
    ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, Bare j z.2.log → Φ z.1 := by
  induction p with
  | ret a => intro h w z m _; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro h w z m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y (h y) w z m
  | ask x k ih =>
    intro h w z m b; obtain ⟨y, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb
    exact ih _ (h _ (quiet_of_bare x (bare_back _ _ z m b))) _ z m b
theorem Ends.ask {Q β : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {Φ : β → Prop} {x} {f : R x → β} (h : ∀ y, ok x y → Φ (f y)) : Ends ok Φ (.ask x fun y => .ret (f y)) := h
theorem Ends.map {Q β γ : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {Φ : γ → Prop} {f : β → γ} (p : Prog Q R β) (h : ∀ y, Φ (f y)) : Ends ok Φ (f <$> p) := by
  rw [map_eq_pure_bind]; exact (Ends.triv p).bind fun y _ => h y
attribute [local irreducible] Ends
theorem calls_quiet (j : Sit) key task B W r : Ends (quiet j) (fun e => ∀ u, e.1.getD 0 0 j ≠ .octets u) (calls key task B W r) := by
  unfold calls
  refine (Ends.triv _).bind fun _ _ => (Ends.mapM (Φ := fun v : Sit → Word Tri => ∀ i, i = j → ∀ u, v i ≠ .octets u) _ (fun n => ?_) _).bind fun a ha =>
    (Ends.triv _).bind fun _ _ => (Ends.triv _).bind fun s _ => (Ends.triv _).bind fun b _ => .map _ fun σ u => ?_
  · refine Ends.each _ (Φ := fun i (v : Word Tri) => i = j → ∀ u, v ≠ .octets u) _ fun i => .ask fun y h e u => ?_
    rcases y with _ | ⟨a, m⟩
    · exact nofun
    · exact fun q => h e u m (by cases q; rfl)
  · rcases a with _ | ⟨v, a⟩
    · exact nofun
    · exact ha v (.head _) j rfl u
abbrev lead : Sit := ⟨0, by decide⟩
theorem first_signs (key : KeyInfo) : lead ∈ (tb key).signers \ Tri.corrupt := by
  simp only [Task.signers]; decide
theorem few_of {D : Form Tri V} {w : Log (layered D)} (h : Forked D w fun _ => 1) : FewForks D w := fun i run x y t rid n l m => by
  have : _ ≤ 1 := h i run x y t rid n l m
  have e : #(t.signers ∩ Tri.corrupt) = 0 := by rw [show Tri.corrupt = ∅ from rfl, inter_empty, card_empty]
  rw [e, show Tri.threshold t.committee = 2 from rfl]
  omega
theorem ages_none {D : Form G V} (w : Log (layered D)) i run x u j rid : ages (w.add (.step i run x (u, none) [])) j rid = ages w j rid := by simp [ages, Log.add]
theorem ages_some {D : Form G V} (w : Log (layered D)) i run x u t r n j rid : ages (w.add (.step i run x (u, some (t, r, n)) [])) j rid = if i = j ∧ r = rid then n :: ages w j rid else ages w j rid := by
  by_cases c : i = j ∧ r = rid
  · rw [if_pos c]; simp [ages, Log.add, c]
  · rw [if_neg c]; simp only [ages, Log.add, List.filterMap_cons, if_neg c]
theorem no_corrupt {N : Setting Tri Unit} : (Tri.corrupt.toList.map .corrupt : List (Event (layered N.form))) = [] := by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
theorem again_lead {N : Setting Tri Unit} {X : Tables} {key task B W r y e}
    (me : e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calls key task B W r) (first N y)).support) (words : Worded key B W e.1.1 e.1.2.1) : Again X (first N y).store lead e.2 := by
  refine (ends_again _ (first N y) (fun run x u m notes h => by simp at h) (fun p e h => (by cases h)) rfl e me).resolve_left fun q => ?_
  obtain ⟨u, h⟩ := words.1 0 (by norm_num) lead
  have := ends_bare _ (calls_quiet lead key task B W r) _ e me q
  generalize (zeros _ ++ _ : Bytes) = m at h
  exact this m h
variable (words : Says) (signs : SignsOnCode)
include words signs
theorem forgedInside : ForgedInside := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, fits, -, y, my, e, me, -, said, -, -, -, ⟨σ, -, valid⟩, marks, -⟩ := signs wide
  have inv := law_inv _ (fun w x => plain_move X y.1 w x) _ _ ⟨rfl, fun i m => (by cases m), fun i run k ⟨_, _, _, m, _⟩ => (by cases m)⟩ e me
  rw [← no_corrupt] at me
  obtain ⟨v, r4, a, b, d, pub, -, i, lone⟩ := lone_at words hN hK my (at_first (again_lead me said) (mem_sdiff.1 (first_signs key)).2
    fun _ _ _ _ _ _ _ m => marks _ _ _ _ _ _ _ _ m ▸ (mem_sdiff.1 (first_signs key)).1)
  have none (j) : ¬ v.log.Corrupt j := by rw [r4.keeps.2]; simp [Log.Corrupt, show Tri.corrupt = ∅ from rfl]
  exact ⟨Tri, N, X, ⟨r.share, r.msg, σ⟩, hN, hK, fits, v, ⟨y, my, r4⟩, a, b, d, few_of d, fun level => goal_moves _ 4 level _ (pub.trans inv.1.symm)
    (fun j => iff_of_false (none j) (inv.2.1 j)) inv.2.2 (fun j run t ⟨_, _, m⟩ => by cases (lone _ _ _ _ _ m).2) valid⟩
theorem once : ForksOnce := fun wide => let ⟨G, N, X, _, a, b, k, w, c, d, e, f, g, _⟩ := forgedInside words signs wide; ⟨G, N, X, a, b, k, w, c, d, e, f, g⟩
theorem whole : WholeFork := fun wide => let ⟨G, N, X, a, b, _, w, ⟨y, my, p, m⟩, d, e, _⟩ := once words signs wide; ⟨G, N, X, a, b, y, my, p, w, m, d, e⟩
omit words in
theorem repeats : DrawRepeats := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, -, -, y, my, e, me, -, said, -, -, -, -, marks, -⟩ := signs wide
  rw [← no_corrupt] at me
  exact ⟨Tri, N, X, hN, hK, first N y, ⟨y, my, .ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩, fun _ _ _ _ _ _ _ _ m => by simp at m,
    at_first (again_lead me said) (mem_sdiff.1 (first_signs key)).2 fun _ _ _ _ _ _ _ m => marks _ _ _ _ _ _ _ _ m ▸ (mem_sdiff.1 (first_signs key)).1⟩
theorem signedFork : SignedFork := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, fits, -, y, my, e, me, -, said, -, mk, sh, sg, marks, line⟩ := signs wide
  refine ⟨N, X, key, task, B, W, r, hN, hK, fits, y, my, e, me, said, mk, sh, sg, line, ?_⟩
  rw [← no_corrupt] at me
  have reach : Reach X (first N y) e.2 := law_inv (Reach X (first N y)) (fun w x h => h.next x) _ _ ⟨.ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩ e me
  obtain ⟨run, tk, period, seed, u, s, x, a, o, ⟨t, rid, n⟩, len, short, op, hs, ⟨d, p, fd⟩, mem⟩ := again_lead me said
  generalize hi : lead = i at op fd mem
  obtain ⟨b, free⟩ := reach.few (fun _ => ⟨0, fun _ _ => rfl⟩) i
  have honest : ¬ e.2.log.Corrupt i := by rw [reach.keeps.2]; simp [Log.Corrupt, show Tri.corrupt = ∅ from rfl]
  rw [← reach.keeps.1] at op fd
  have o₁ := op _ b (free _ le_rfl)
  have un : u = (u.1, none) := Prod.ext rfl (opens_none N X i _ _ b tk period seed _ o₁)
  have v := batch_mark N X i (e.2.store i) { e.2.bench i with procs := update (e.2.bench i).procs b (some s) } d b p s a x hs
  rw [fd] at v
  obtain ⟨z, q, r'⟩ := Option.map_eq_some_iff.1 v
  have si : i ∈ t.signers \ Tri.corrupt := by rw [marks _ _ _ _ _ _ _ _ mem]; exact hi ▸ first_signs key
  refine ⟨i, b, tk, period, seed, a, ?_⟩
  have r2 := (reach.next (.step i 0 (.inr (.open b tk period seed)))).next (.step i 0 (.inr (.feed b a)))
  have L : (World.move X (.step i 0 (.inr (.feed b a))) (World.move X (.step i 0 (.inr (.open b tk period seed))) e.2).2).2.log =
      (e.2.log.add (.step i 0 (.inr (.copy 0 0)) (u.1, none) [])).add (.step i 0 (.inr (.copy 0 0)) (o, some (t, rid, n)) []) := by
    generalize h₁ : (World.move X (.step i 0 (.inr (.open b tk period seed))) e.2).2 = w₁
    have e₁ : w₁ = { e.2 with log := e.2.log.add (.step i 0 (.inr (.copy 0 0)) u []), bench := update e.2.bench i { e.2.bench i with procs := update (e.2.bench i).procs b (some s) } } := by
      rw [← h₁]; simp only [World.move]; rw [if_pos ⟨len, honest, by simp⟩]; simp only [step]; rw [o₁]; rfl
    simp only [World.move]; rw [if_pos ⟨short b, by rw [e₁]; simpa [Log.Corrupt, Log.add] using honest, by simp⟩]
    have : step N X i (w₁.store i) (w₁.bench i) (.inr (.feed b a)) = some z := by rw [e₁]; simp only [step, update_self, Option.elim]; exact q
    rw [this, ← r', ← un, e₁]; rfl
  intro w
  have L' : w.log = _ := L
  refine ⟨Reach.whole words hN hK my r2, fun F => ?_, (fun v => ⟨v, few_of v⟩) ?_⟩
  · rw [L'] at F
    have := F i 0 (.inr (.copy 0 0)) o t rid n [] (.head _)
    have nd := by_contra fun u => (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 this)) si) u
    rw [ages_some, if_pos ⟨rfl, rfl⟩, ages_none] at nd
    exact (List.nodup_cons.1 nd).1 (List.mem_filterMap.2 ⟨_, mem, by simp⟩)
  · rw [L']
    intro j run' x' u' t' rid' n' l' m'
    have old : #{c ∈ t'.signers \ Tri.corrupt | ¬ (ages e.2.log c rid').Nodup} = 0 := by
      have : t' = tb key := by
        simp only [Log.add, List.mem_cons] at m'
        rcases m' with m' | m' | m'
        · cases m'; exact marks _ _ _ _ _ _ _ _ mem
        · cases m'
        · exact marks _ _ _ _ _ _ _ _ m'
      by_contra ne
      obtain ⟨c, hc⟩ := card_pos.1 (Nat.pos_of_ne_zero ne)
      obtain ⟨hs', nd⟩ := mem_filter.1 hc
      have ⟨k, hk⟩ : ∃ k, k ∈ ages e.2.log c rid' := by
        cases q : ages e.2.log c rid' with
        | nil => rw [q] at nd; exact (nd List.nodup_nil).elim
        | cons k _ => exact ⟨k, .head _⟩
      obtain ⟨ev, mev, hev⟩ := List.mem_filterMap.1 hk
      split at hev
      swap; · cases hev
      split_ifs at hev with q
      have tt := marks _ _ _ _ _ _ _ _ mev
      have := line _ _ _ _ _ _ _ _ mev
      rw [tt, q.2, ← ‹t' = tb key›] at this
      exact ne (Nat.le_zero.1 this)
    refine card_le_one.2 fun a ha b hb => ?_
    have sole (c : Party Tri) (hc : c ∈ {c ∈ t'.signers \ Tri.corrupt | ¬ (ages ((e.2.log.add (.step i 0 (.inr (.copy 0 0)) (u.1, none) [])).add (.step i 0 (.inr (.copy 0 0)) (o, some (t, rid, n)) [])) c rid').Nodup}) : c = i := by
      by_contra ne; apply (mem_filter.1 hc).2
      rw [ages_some, if_neg fun q => ne q.1.symm, ages_none]
      exact not_not.1 (filter_eq_empty_iff.1 (card_eq_zero.1 old) (mem_filter.1 hc).1)
    exact (sole a ha).trans (sole b hb).symm
end Fork
end Refine.MoulinHelpedSealed
