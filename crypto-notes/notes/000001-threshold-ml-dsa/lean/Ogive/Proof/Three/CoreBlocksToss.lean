import Ogive.Proof.Three.CoreBlocksTossLaw
import Ogive.Proof.Three.Base
/-! # The last game and the core: the toss -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type} {g : Table Γ} {S : Seats Γ} {pid : Hash} {J : ℕ} {xs : Fin J → Known Γ}

theorem mem_tossedAll {y} : y ∈ tossedAll g S pid xs ↔ ∃ j : Fin J, ∃ c, ¬ Hidden S c ∧
    (y = ⟨.stream (g (.ora (ky (.pool (S.group c) pid)))) pid (S.group c) (.nonce (g (.toss pid)) j), (xs j c).1⟩ ∨
      y = ⟨.stream (g (.ora (ky (.pool (S.group c) pid)))) pid (S.group c) (.noise (g (.toss pid)) j), (xs j c).2⟩) := by
  simp only [tossedAll, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, m⟩
    simp only [List.mem_flatten, List.mem_ofFn] at m
    obtain ⟨_, ⟨c, rfl⟩, m⟩ := m
    unfold tossed at m; split_ifs at m with h
    · cases m
    · exact ⟨j, c, h, by simpa using m⟩
  · rintro ⟨j, c, h, m⟩
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    simp only [List.mem_flatten, List.mem_ofFn]
    exact ⟨_, ⟨c, rfl⟩, by rw [tossed, if_neg h]; simpa using m⟩
theorem knows_tossed (s : Seated .three S) (w : Written Γ) (j : Fin J) : Knows g (put w (tossedAll g S pid xs)) S pid (g (.toss pid)) j (xs j) := by
  intro c h
  have o : Γ.u ∈ S.group c := not_not.1 h
  have k (w) : view g w (ky (.pool (S.group c) pid)) = g (.ora (ky (.pool (S.group c) pid))) := (view_overt g w (z := ky (.pool (S.group c) pid)) o).symm
  have v (w : Written Γ) (k x y) (e : w (.stream k pid (S.group c) x) = some y) : view g w (pt (.stream k pid (S.group c) x)) = y := by
    rw [← view_overt g w (z := pt (.stream k pid (S.group c) x)) o]; simp only [seenPub, pub, e]; rfl
  have same {j' : Fin J} {c'} (a : S.group c = S.group c') (b : j.val = j'.val) : c = c' ∧ j = j' := ⟨group_one s a, Fin.ext b⟩
  constructor <;> rw [eval_stream, k] <;> refine v _ _ _ _ (put_on (mem_tossedAll.2 ⟨j, c, h, by simp⟩) fun b hb => ?_) <;>
    obtain ⟨j', c', -, m | m⟩ := mem_tossedAll.1 hb <;> obtain ⟨m, m'⟩ := Sigma.mk.inj m <;> injection m with _ _ a m <;> first | contradiction | skip
  all_goals
    injection m with _ m
    obtain ⟨rfl, rfl⟩ := same a m
    exact eq_of_heq m'
theorem flat_tossed (key : Fin 3 → Key) (hk : ∀ c, ¬ Hidden S c → key c = g (.ora (ky (.pool (S.group c) pid)))) :
    ((List.finRange J).flatMap fun j : Fin J => ((List.finRange 3).filter (¬ Hidden S ·)).flatMap fun c =>
      ([⟨.stream (key c) pid (S.group c) (.nonce (g (.toss pid)) j), (xs j c).1⟩, ⟨.stream (key c) pid (S.group c) (.noise (g (.toss pid)) j), (xs j c).2⟩] : Entries Γ)) =
    tossedAll g S pid xs := by
  simp only [tossedAll, List.ofFn_eq_map, ← List.flatMap_def]
  refine congrArg (List.flatMap · _) (funext fun j => ?_)
  generalize List.finRange 3 = l
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : Hidden S c
    · rw [List.filter_cons_of_neg (by simpa using h), List.flatMap_cons, tossed, if_pos h, ih]; rfl
    · rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, List.flatMap_cons, tossed, if_neg h, ih, hk c h]
theorem staged_off {A : Mat} {e : Extra Γ} {T T' : Lazy Γ} (k : ∀ y, T' (.coins A y) = T (.coins A y)) {pid toss j st} (h : Staged A e T S pid toss j st) :
    Staged A e T' S pid toss j st := by
  have : nonces A T' S pid toss j = nonces A T S pid toss j := funext fun c => by simp only [nonces, k]
  exact ⟨h.1, fun a K v t p l q => by simp only [k, this]; exact h.2 a K v t p l q⟩
theorem mem_of_pick {G A t d} {l : Listed (Ask .three Γ)} {coin : Fin 3 → Key} {n z pk} (h : eval G (pick (Γ := Γ) (f := .three) A t d l coin n).run = some (z, pk)) : z ∈ l.places := by
  rw [eval_pick] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
  cases h; exact List.mem_of_getElem? hx
theorem right_then {γ δ δ' : Type} {A x σ σ'} {μ : PMF δ} {q : Front.Code Γ γ} {f : γ → Front.Code Γ δ'} {a r} (hr : rsem g A x q σ = .pure (a, σ'))
    (h : Le μ (rsem g A x (f a) σ') r) : Le μ (rsem g A x (q >>= f) σ) r := by rw [rsem_bind, hr, PMF.pure_bind]; exact h
theorem Tied.toss {A x} {β β' : Books Γ} {e w T T' σ} {P₀ : Pool Γ} (td : Tidy (direct 3) β e) (rel : Tied g A x β e w T σ) (new : β.pools pid = none) (s : Seated .three S)
    (off : Off (fun z => ∃ j, TossCell pid j z) T T') (p₀ : P₀.S = S ∧ P₀.toss = g (.toss pid) ∧ P₀.J = J) (hk : β'.key = β.key)
    (hp : β'.pools = update β.pools pid (some P₀)) (hb : β'.base = update β.base pid β.tosses) (ht : β'.tosses = β.tosses + J) (hl : β'.lists = β.lists)
    (hv : β'.live = β.live) (hs : β'.sent = β.sent) (hg : β'.stages = β.stages) :
    Tied g A x β' e (put w (tossedAll g S pid xs)) T' { σ with attempts := σ.attempts ++ fresh ⟨S, s⟩ xs } := by
  have r := rel.rewrite (w' := put w (tossedAll g S pid xs)) td (put_settled fun y m => by
    obtain ⟨j, c, -, rfl | rfl⟩ := mem_tossedAll.1 m <;> · show ¬ (β.pools pid).isSome; rw [new]; nofun)
  have ne {pid' P} (h : β.pools pid' = some P) : pid' ≠ pid := fun k => by rw [k, new] at h; cases h
  have coins (y) : T' (.coins A y) = T (.coins A y) := off _ fun ⟨_, _, h⟩ => by rcases h with h | h <;> cases h
  have seat {i pid' P} (h : β.pools pid' = some P) : β'.seat i pid' = β.seat i pid' := by
    unfold Books.seat; rw [hp, update_of_ne (ne h)]
  refine ⟨by rw [hk]; exact r.1, by rw [ht, ← r.count]; simp [fresh], fun pid' P j hP hj => ?_, fun z n => ?_, r.5, fun mu m => ?_,
    fun i pid' b K y P h hP => ?_, fun i d c l P hc ha => ?_, by rw [hl, hk, hg]; exact r.9, fun i d l k y n h h' hy hn => ?_⟩
  · rw [hp] at hP; rw [hb]
    by_cases k : pid' = pid
    · subst k
      rw [update_self] at hP ⊢; cases hP
      obtain ⟨rfl, e₁, rfl⟩ := p₀
      refine ⟨s, xs ⟨j, hj⟩, .tossed, ?_, e₁ ▸ knows_tossed s w ⟨j, hj⟩, fun _ => rfl, fun b K v t p => ?_⟩
      · rw [← r.count]
        show (σ.attempts ++ _)[_]? = _
        rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
        exact (List.getElem?_ofFn ..).trans (dif_pos hj)
      · obtain ⟨-, P, hP, -⟩ := td.blocks.plan _ _ _ _ p; exact (ne hP rfl).elim
    · rw [update_of_ne k] at hP ⊢
      obtain ⟨h, kn, st, at', kw, sg⟩ := r.tossed pid' P j hP hj
      exact ⟨h, kn, st, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1).trans at', kw, staged_off coins sg⟩
  · have up (pid') (h : pid' = pid ∨ (β.pools pid').isSome) : (β'.pools pid').isSome := by
      rw [hp]
      by_cases k : pid' = pid
      · rw [k, update_self]; rfl
      · rw [update_of_ne k]; exact h.resolve_left k
    by_cases k : ∃ j, TossCell pid j z
    · obtain ⟨j, G, rfl | rfl⟩ := k <;> exact up _ (.inl rfl)
    · have := r.read z (off z k ▸ n)
      cases z <;> simp only [Used, hv] at this ⊢ <;> first | exact up _ (.inr this) | exact this
  · obtain ⟨i, d, l, a, b, c⟩ := r.placed mu m; exact ⟨i, d, l, by rw [hl]; exact a, by rw [hv]; exact b, c⟩
  · rw [hs] at h
    obtain ⟨P', hP', -⟩ := td.blocks.sent _ _ _ _ _ h
    exact r.sound i pid' b K y P h ((seat hP').symm.trans hP)
  · refine r.coined i d c l P hc ?_
    cases h : β.lists (i, d) with
    | none => simp only [Books.at, hl, h] at ha; cases ha
    | some l' =>
      obtain ⟨P', hP', -⟩ := td.lists.lists i d l' h
      simp only [Books.at, hl, h, Option.bind_eq_bind, Option.bind_some] at ha ⊢
      rw [← seat hP']; exact ha
  · rw [hl] at h; rw [hk] at h'; rw [hv] at hy
    obtain ⟨z, pk, kd, kn, p, at'⟩ := r.passed i d l k y n h h' hy hn
    obtain ⟨_, -, -, -, -, -, -, -, -, -, all⟩ := td.lists.lists i d l h
    obtain ⟨-, P, hP, -⟩ := all z (mem_of_pick p)
    refine ⟨z, pk, kd, kn, p, ?_⟩
    have : nonces A T' l.more.S z.pid z.toss z.j = nonces A T l.more.S z.pid z.toss z.j := funext fun c => by simp only [nonces, coins]
    rw [hb, update_of_ne (ne hP), this]
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1).trans at'
theorem tie_toss (pid : Hash) (S : Seats Γ) (J named) : Tie (.toss pid S J named) := by
  intro g a x β e w T σ td rel al
  obtain ⟨key, new, s, -, room⟩ : Pre β e (.toss pid S J named) := al.1 (by decide)
  have unread (j z) (h : TossCell pid j z) : T z = none := by
    by_contra n
    have := rel.read z n
    obtain ⟨G, rfl | rfl⟩ := h <;> · have : (β.pools pid).isSome := this
                                     rw [new] at this; cases this
  simp only [step, Front.answer, Front.toss, dif_pos s]
  rw [lsem_map, rsem_bind, rsem_cell, PMF.pure_bind, rsem_bind,
    rsem_tosses g a.2 x ⟨S, s⟩ J σ (by rw [rel.key.1]; exact (Option.isSome_map ..).trans key) (by rw [rel.count]; exact room)]
  refine Le.mapLeft ?_
  rw [← PMF.bind_pure (lsem ..)]
  erw [PMF.bind_map]
  refine (le_toss g a.2 s pid J w T unread).bind fun ⟨y, T'⟩ xs ⟨off, ey⟩ => ?_
  cases (show y = _ from ey)
  simp only [Function.comp]
  refine right_then (a := fun c => if Hidden S c then 0 else g (.ora (ky (.pool (S.group c) pid)))) (rsem_each_pure g a.2 x _ fun c => ?_) ?_
  · split_ifs with h
    · rfl
    · exact (rsem_run g a.2 w x _ (noDraw_F (.pool (S.group c) pid))).trans
        (congrArg (fun k => PMF.pure (k, _)) (view_overt g w (z := ky (.pool (S.group c) pid)) (not_not.1 h)).symm)
  exact Le.pure (.inr ⟨by simp only [Option.elim]; rw [← flat_tossed (xs := xs) _ fun c h => if_neg h]; rfl,
    rel.toss (P₀ := ⟨S, 0, g (.toss pid), J, 0, 0, 0, named⟩) td new s off ⟨rfl, rfl, rfl⟩ rfl (by dsimp only) (by dsimp only) rfl rfl rfl rfl rfl⟩)
end Ogive.Three.Proof.CoreTie
