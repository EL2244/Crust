import Graupel.Moves.Proof.RareKeyTied
import Graupel.Moves.Quantum.Proof.KeyStoredBase
/-! # Each hidden stored key is the name of a handle -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Stored
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {u : ℕ} {F : Prims E L kem.CT} {f : Handle u → Key} {v : Vault L kem} {keeps : Party → ℕ}
  {γ : Ghost L kem (Handle u)} {s : Seat L} {r : ℕ} {rid : Digest} {l : List (Mark L kem.CT)} {κ : Pairs L kem} {Q : ℕ} {ρ : Room L}

/-- The number of handles of two parties that are made. -/
def made (γ : Ghost L kem (Handle u)) (p : Party × Party) : ℕ := #(univ.filter fun n : Fin u => γ.tied (p, n) ≠ none)
theorem spare_some {p} (h : made γ p < u) : ∃ n, spare γ p = some n := by
  refine ⟨_, dif_pos (Classical.not_forall_not.1 fun a => h.ne ?_)⟩
  rw [made, filter_true_of_mem fun n _ => a n, card_univ, Fintype.card_fin]
theorem sown_made (p) : made (sown v γ s r rid) p ≤ made γ p + if s.2 = p.1 then 1 else 0 := by
  refine (card_le_card (t := univ.filter (fun n : Fin u => γ.tied (p, n) ≠ none) ∪ if s.2 = p.1 then (spare γ p).toFinset else ∅)
    fun n m => ?_).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  · by_cases o : ∃ z, New v γ s r rid z (p, n)
    · obtain ⟨_, a, -, b⟩ := o
      exact mem_union_right _ (by rw [if_pos a.symm]; exact Option.mem_toFinset.2 b)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun e => (mem_filter.1 m).2 ((if_neg o).trans e)⟩)
  · split
    · cases spare γ p <;> simp
    · rfl
variable (f v keeps γ) in
/-- Handles are left for the shares to come, each read that gives a stored key was written, and each hidden stored key is a name. -/
structure Holds : Prop where
  good : Good γ
  room : ∀ p, made γ p + keeps p.1 ≤ u
  read : ∀ tid lo hi a b rid p q k c, .used (.link tid lo hi a b) k (.stored rid p q) true ∈ v.log → Alike (a, b) ((c, p), c, q) →
    γ.W (cell (.link tid lo hi a b) (.stored rid p q)) ≠ none
  slot : ∀ a o j, v.origin a = some o → j ≠ a.2 → j.val < o.2.2 → a ∉ v.fallen → (a.1, j) ∉ v.fallen →
    ∃ η, f η = (v.ring a).held j ∧ ({η.1.1, η.1.2} : Finset Party) = {a.2, j} ∧ ∃ e ∈ γ.tied η, Alike e (a, a.1, j)
theorem Holds.sown (h : Holds f v keeps γ) (o : 1 ≤ keeps s.2) {j tid lo hi a b} (n : j ≠ s.2)
    (e : v.link s r (newNo j) = some (.link tid lo hi a b)) (al : Alike (s, s.1, j) (a, b)) :
    (sown v γ s r rid).W (cell (.link tid lo hi a b) (.stored rid (min s.2 j) (max s.2 j))) ≠ none := by
  by_cases w : γ.W (cell (.link tid lo hi a b) (.stored rid (min s.2 j) (max s.2 j))) = none
  · obtain ⟨i, z⟩ := spare_some (γ := γ) (p := (s.2, j)) (by have := h.room (s.2, j); dsimp only at this; omega)
    have : New v γ s r rid _ ((s.2, j), i) := ⟨rfl, ⟨n, _, _, _, _, _, e, al, rfl,
      fun k m => h.read _ _ _ _ _ _ _ _ _ _ m (alike_trans (alike_symm al) (alike_sorted ..)) w, w⟩, z⟩
    rw [this.wrote.1]; nofun
  · rcases sown_W (γ := γ) (v := v) (s := s) (r := r) (rid := rid) (z := cell (.link tid lo hi a b) (.stored rid (min s.2 j) (max s.2 j))) with p | ⟨_, p⟩
    exacts [fun z => w (p.symm.trans z), absurd p.blank w]
/-- A new read that gives a stored key belongs to a call that keeps a share. -/
theorem stored_news {g : Val L kem} {x h k rid p q} (m : .used h k (.stored rid p q) true ∈ news F g x v) : ∃ s ek r handle share N j,
    x = .key s ek (.keep r rid handle share N) ∧ j ≠ s.2 ∧ v.link s r (newNo j) = some h ∧ p = min s.2 j ∧ q = max s.2 j := by
  rcases x with ⟨s, ek, c⟩ | _ | ⟨s, _⟩ | _ | _
  · rw [news_key] at m
    rcases List.mem_append.1 m with m | m
    · cases c <;> simp [closing] at m
    obtain ⟨y, i, m⟩ := List.mem_flatMap.1 m
    have : v.label s y.1 = some h ∧ y.2.2 = .stored rid p q := by
      rcases mem_marks m with ⟨e, -⟩ | ⟨h', j, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> simp only [Event.used.injEq, reduceCtorEq, and_false] at e
      exact ⟨e.1 ▸ j, e.2.2.1.symm⟩
    rcases c with _ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | _ <;> simp only [reads] at i
    case link =>
      cases z : (v.ring s).sent r k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at i
      rcases i with rfl | rfl <;> cases this.2
    case keep =>
      rcases List.mem_cons.1 i with rfl | i; · cases this.2
      obtain ⟨j, o, rfl⟩ := List.mem_map.1 i
      obtain ⟨a, b⟩ := this
      cases b
      exact ⟨_, _, _, _, _, _, j, rfl, by simpa using o, a, rfl, rfl⟩
    all_goals cases List.mem_singleton.1 i; cases this.2
  · cases List.mem_singleton.1 m
  · simp only [news] at m
    cases z : v.origin s <;> simp [z] at m
  all_goals cases m
/-- A call that keeps no share and picks no keys leaves the stored keys. -/
theorem turn_held {g : Val L kem} {x} (a) (n : ∀ ek r rid h share N, x ≠ .key a ek (.keep r rid h share N)) :
    (turn F g x v).2.origin a = v.origin a ∧ ((∀ keys, x ≠ .pick keys) → ((turn F g x v).2.ring a).held = (v.ring a).held) := by
  rcases x with ⟨b, ek, y⟩ | _ | _ | _ | _ <;> try exact ⟨rfl, fun _ => rfl⟩
  swap; · exact ⟨rfl, fun o => absurd rfl (o _)⟩
  rw [(turn_key ..).2.2.2.2]
  by_cases e : a = b
  · subst e
    rw [update_self]
    cases y <;> try exact ⟨rfl, fun _ => rfl⟩
    · refine ⟨by simp only [turn, Vault.after]; split <;> rfl, fun _ => ?_⟩
      simp only [ringed]; cases (v.ring a).sent _ _ <;> rfl
    · exact absurd rfl (n _ _ _ _ _ _)
  · refine ⟨?_, fun _ => by rw [update_of_ne e]⟩
    cases y <;> simp only [turn, Vault.after] <;> first | rfl | (split <;> rfl) | exact update_of_ne e ..
theorem Holds.step {g : Val L kem} {x c} (h : Holds f v keeps γ) (a : Sane κ Q ρ (v, l)) (o : ρ.Lets x) (o' : ∀ j, (Steady.Door.keeps j x).toNat ≤ keeps j)
    (d : .odd ∉ warned l v x) (val : ∀ tid lo hi a b k rid p q η c', (plant x v γ c).W (cell (.link tid lo hi a b) (.stored rid p q)) = some (η, c') →
      g (some (.link tid lo hi a b), k, .stored rid p q) = xor (f η) c') :
    Holds f (turn F g x v).2 (fun j => keeps j - (Steady.Door.keeps j x).toNat) (plant x v γ c) := by
  have up {b} (n : b ∉ (turn F g x v).2.fallen) : b ∉ v.fallen := fun m => n ((turn_fallen ..).2 (.inl m))
  refine ⟨h.good.plant .., fun p => ?_, fun tid lo hi b b' rid p q k c' m al => ?_, fun b w j e n lt i i' => ?_⟩
  · have := h.room p; have := o' p.1
    rcases plant_cases x v γ c with ⟨z, -⟩ | ⟨s, _, r, rid, _, _, _, rfl, z⟩ <;> rw [z]; · omega
    have := sown_made (v := v) (γ := γ) (s := s) (r := r) (rid := rid) p
    by_cases e : s.2 = p.1 <;> simp only [Steady.Door.keeps, e, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, if_true, if_false] at * <;> omega
  · rw [turn_log] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨s, ek, r, _, _, _, j, rfl, n, e, rfl, rfl⟩ := stored_news m
      refine h.sown (by simpa [Steady.Door.keeps] using o' s.2) n e (alike_trans ?_ (alike_symm al))
      obtain rfl : c' = s.1 := by
        obtain ⟨_, _, _, _, z | z⟩ := a.link _ _ _ _ e <;> cases z <;> rcases al with z | z <;>
          first | exact (congrArg (·.1.1) z).symm | exact (congrArg (·.2.1) z).symm
      exact alike_sorted ..
    · obtain ⟨w, z⟩ := Option.ne_none_iff_exists'.1 (h.read _ _ _ _ _ _ _ _ _ _ m al)
      rw [plant_W z]; nofun
  by_cases z : ∃ ek r rid h share N, x = .key b ek (.keep r rid h share N)
  swap
  · obtain ⟨p, q⟩ := turn_held (F := F) (g := g) (v := v) b fun _ _ _ _ _ _ y => z ⟨_, _, _, _, _, _, y⟩
    rw [p] at e
    rw [q fun _ y => by subst y; cases (congrFun (a.blank o.1).2.1 b).symm.trans e]
    obtain ⟨η, t, t', e', m, al⟩ := h.slot b w j e n lt (up i) (up i')
    exact ⟨η, t, t', e', plant_tied m, al⟩
  obtain ⟨ek, r, rid, handle, share, N, rfl⟩ := z
  obtain rfl : (rid, handle, N) = w := Option.some.inj ((update_self b _ v.origin).symm.trans e)
  have od := Tie.even (s := (v, l)) d
  simp only [Odd, not_exists, not_and, not_forall] at od
  obtain ⟨h', y, y'⟩ := od j lt n (up i')
  have en : h'.ends = (b, b.1, j) ∨ h'.ends = ((b.1, j), b) := by
    by_contra z; exact absurd (not_or.1 z).2 (by simpa using y' (not_or.1 z).1)
  have sh : v.Hidden h' := by rcases en with z | z <;> rw [Vault.Hidden, z]; exacts [⟨up i, up i'⟩, ⟨up i', up i⟩]
  obtain ⟨tid, lo, hi, p, q, rfl⟩ : ∃ t lo hi p q, h' = .link t lo hi p q := by
    obtain ⟨_, _, _, _, z | z⟩ := a.link _ _ _ _ y <;> exact ⟨_, _, _, _, _, z⟩
  have al : Alike (b, b.1, j) (p, q) := en.imp Eq.symm fun z => (congrArg Prod.swap z).symm
  obtain ⟨⟨η, c'⟩, w⟩ := Option.ne_none_iff_exists'.1 (h.sown (rid := rid) (by simpa [Steady.Door.keeps] using o' b.2) n y al)
  obtain ⟨rfl, e', m, _, _, _, _, _, _, _, _, _, z, al', -, t⟩ := (h.good.plant (.key b ek (.keep r rid handle share N)) v c).2 _ _ _ w
  cases z
  refine ⟨η, ?_, t.trans (pair_sorted ..).symm, e', m, alike_trans al' (alike_symm al)⟩
  rw [(turn_key ..).2.2.2.2, update_self]
  simp only [ringed, update_of_ne n, pairs, n, if_false, look, peek, worth]
  rw [aim_shut (u := .made r (newNo j)) y sh, val _ _ _ _ _ _ _ _ _ _ _ w, Rare.xor_zero]
/-- A read under a hidden stored key has its handle. -/
theorem Holds.covers {x h k y} (t : Holds f v keeps γ) (a : Sane κ Q ρ (v, l)) (o : ∀ s ek c, x = .key s ek c → Steady.Shaped s c)
    (d : .odd ∉ warned l v x) (m : (some h, k, y) ∈ raws F v x) (sh : v.Hidden h) (i : ¬ Steady.Shut 4 h) :
    ∃ η, f η = k ∧ (∀ y', tagOf y' = tagOf y → sides y' = some {η.1.1, η.1.2}) ∧ ∃ e ∈ γ.tied η, Alike e h.ends := by
  rcases x with ⟨s, ek, c⟩ | _ | _ | _ | _
  swap; · exact absurd sh (shown_spec (congrArg Prod.fst (List.mem_singleton.1 m)).symm).1
  any_goals cases m
  replace m := List.mem_map.1 m
  obtain ⟨w, m, z⟩ := m
  replace z : aim v s w.1 w.2.1 w.2.2 = some h ∧ w.2.1 = k ∧ w.2.2 = y := by simpa only [seen, Prod.mk.injEq] using z
  obtain ⟨z, rfl, rfl⟩ := z
  have lab : v.label s w.1 = some h := by
    by_cases p : ∃ h' ∈ v.label s w.1, v.Hidden h'
    · obtain ⟨h', p, p'⟩ := p; rw [aim_shut p p'] at z; exact z ▸ p
    · rw [aim_open fun h' j j' => p ⟨h', j, j'⟩] at z; exact absurd sh (shown_spec z).1
  have fin {j k} {x : PrfIn kem.CT} (lab : v.label s (.held j) = some h) (n : j ≠ s.2) (st : ¬ v.Stray s j) (e : k = (v.ring s).held j) (one : Single x)
      (sd : sides x = some {s.2, j}) :
      ∃ η, f η = k ∧ (∀ y', tagOf y' = tagOf x → sides y' = some {η.1.1, η.1.2}) ∧ ∃ e ∈ γ.tied η, Alike e h.ends := by
    have hh := Tie.held_hidden lab sh
    simp only [Vault.label, n, if_false, Option.some.injEq] at lab
    subst lab
    rcases p : v.origin s with _ | q
    · rw [p] at i; exact absurd (by decide : 1 ≤ 4) i
    obtain ⟨η, b, b', e', m, al⟩ := t.slot s q j p n (by simpa [Vault.Stray, p] using st) hh.1 hh.2
    exact ⟨η, e ▸ b, fun y' z => by rw [one.eq z, sd, b'], e', m, alike_trans al (alike_sorted ..)⟩
  have own {x : Prop} (lab : v.label s (.held s.2) = some h) : x := by
    simp only [Vault.label, if_true, Option.some.injEq] at lab
    subst lab; refine absurd ?_ i; cases v.origin s <;> simp [Steady.Shut]
  have coin {me} {x : Prop} (lab : v.label s (coinAt s me) = some h) : x := by
    unfold coinAt at lab; split at lab; exacts [own lab, by cases lab; exact absurd (by decide : 1 ≤ 4) i]
  have link {r k} {x : Prop} (lab : v.label s (.made r k) = some h) : x := by
    obtain ⟨_, _, _, _, rfl | rfl⟩ := a.link _ _ _ _ lab <;> exact absurd (le_refl 4) i
  have od := Tie.even (s := (v, l)) d
  have sp := o _ _ _ rfl
  rcases c with ⟨j, _ | _ | _⟩ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [firsts, reads] at m
  case link =>
    cases z : (v.ring s).sent r k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · obtain ⟨_, _, rfl, -⟩ := got_spec lab; exact absurd (by decide : 3 ≤ 4) i
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 lab; exact absurd (by decide : 3 ≤ 4) i
  case keep => obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact link lab
  all_goals cases List.mem_singleton.1 m
  · obtain ⟨⟨⟩, n⟩ := sp; exact fin lab n od rfl trivial (congrArg _ (pair_sorted ..).symm)
  · obtain ⟨⟨⟩, n⟩ := sp; exact fin lab n od rfl trivial (congrArg _ (pair_sorted ..).symm)
  · exact own (sp.2 ▸ lab)
  · exact coin lab
  · exact coin lab
  · exact link lab
  · exact fin lab sp.2 od rfl trivial (congrArg _ sp.1)
  · exact link lab
  · exact fin lab sp.2 od rfl trivial (congrArg _ sp.1)
  · exact link lab
theorem Spoilt.of_odd {n} (m : .odd ∈ n) : Spoilt 5 (n ++ l) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem m
  exact ⟨.odd, q ++ l, ⟨p, by simp⟩, fun z => z.2, .inl (.inl rfl)⟩
/-- **Stored keys have a naming with two handles for each share of a party.** -/
theorem stored : Exists' 5 fun _ u => 2 * u := fun E L kem F u => ⟨naming L kem u,
  { few := few_of _ few
    stays := fun _ _ _ _ _ _ => plant_tied
    fit₀ := fun _ _ _ e => nomatch e
    fit := fun _ _ _ v _ x _ c _ _ _ a => fit x v c a
    blind := fun x _ _ _ c c' a _ => blind x c c' a
    start := fun _ _ _ _ _ n => absurd rfl n
    drawn := .inr drawn
    covers := fun g κ e f m n => by
      refine ⟨fun s => Holds s.f s.v s.ρ.keeps s.γ, ⟨⟨fun _ _ _ _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩, fun p => ?_,
        fun _ _ _ _ _ _ _ _ _ _ m => (nomatch m), fun _ _ _ e => nomatch e⟩, fun s x t ⟨⟨_, a⟩, _⟩ fr o => ?_⟩
      · exact (congrArg (· + u) (card_eq_zero.2 (filter_false_of_mem fun _ _ z => z rfl))).trans_le (Nat.zero_add u).le
      have d : .odd ∉ warned s.l s.v x := fun m => fr.2 (Spoilt.of_odd m)
      refine ⟨?_, fun _ => t.step a o.1 o.2.2.2 d fun tid lo hi p q k rid i j η c w => ?_⟩
      · rintro (⟨h, k, y, m, sh, -, i, z⟩ | ⟨_, _, _, _, _, _, _, -, z, -⟩)
        exacts [z (t.covers a o.2.1 d m sh i), z (by decide : 1 ≤ 4)]
      · have : written 5 s.f s.v.Inner (planted (freely 5 g s) x s, some (.link tid lo hi p q), k, .stored rid i j) = some (xor (s.f η) c) := by
          have e : within (5 - 1) (some (.link tid lo hi p q : Label L kem.CT)) = some (.link tid lo hi p q) := by simp [within, Steady.Shut]
          rw [written, e]
          exact congrArg (Option.bind · _) w
        rw [freely, reader, this]; rfl }⟩
end Graupel.Reshare.Moves.Named.Stored
