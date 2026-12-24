import MoulinHelped.Sealed.Keys.Stored.Pairs
import MoulinHelped.Sealed.Keys.Proof.More
/-! # One name gives one key -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {α β : Type} {bad : Party G → Prop} {i : Party G}

/-- Each name of i toward j holds a ciphertext that i made. -/
def MadeBy (z : Vault G) (i j : Party G) (h : Option (Handle G)) : Prop := ∀ x ∈ h, (some i, j, x.from i j) ∈ z.knows
theorem fit_grows {z z' : Vault G} {q : Desk G} (h : q.Fit (MadeBy z i) i) (s : z.knows ⊆ z'.knows) : q.Fit (MadeBy z' i) i :=
  ⟨fun p a m => ⟨(h.1 p a m).1, fun j x v => s ((h.1 p a m).2.1 j x v), fun j v y x w => s ((h.1 p a m).2.2 j v y x w)⟩, fun r m j x v => s (h.2 r m j x v)⟩
theorem kem_grows (c) (x : Kem G) (z : Vault G) : Pay (fun _ => 0) (x.serve c z : Prog (Oracle G) (Oracle.Ans G) _) 0 fun y => z.knows ⊆ y.2.knows := by
  cases x with
  | encaps j m => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => List.subset_cons_self ..)
  | secret j y => rw [Kem.serve]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => List.Subset.refl _), .ret (List.Subset.refl _)]
theorem real_grows (p : Real G α) (z : Vault G) : Pay (fun _ => 0) (p.serve ((layered W).link bad i) z) 0 fun y => z.knows ⊆ y.2.knows := by
  induction p generalizing z with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact fun b _ => ih b z
  | ask x k ih =>
    refine Pay.bind (n := 0) (m := 0) (P := fun y => z.knows ⊆ y.2.knows) ?_ fun y u => (ih y.1 y.2).mono le_rfl fun _ v => List.Subset.trans u v
    cases x with
    | inl x => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => List.Subset.refl _)
    | inr x => exact kem_grows _ x z
theorem served_bind {p : Real G α} {f : α → Real G β} {z : Vault G} {P : α × Vault G → Prop} {T} (h : Pay (fun _ => 0) (p.serve ((layered W).link bad i) z) 0 P)
    (h' : ∀ y, P y → Pay (fun _ => 0) ((f y.1).serve ((layered W).link bad i) y.2) 0 T) : Pay (fun _ => 0) ((p >>= f).serve ((layered W).link bad i) z) 0 T := by
  rw [show (p >>= f).serve ((layered W).link bad i) z = _ from Prog.serve_bind ..]
  exact Pay.bind (n := 0) (m := 0) h h'
theorem sends_known (spare hedge s τ) (L : List (Party G)) (z : Vault G) :
    Pay (fun _ => 0) (((L.mapM fun j => wish (.send s τ j)).via (Wish.real i spare hedge)).serve ((layered W).link bad i) z) 0
      fun y => z.knows ⊆ y.2.knows ∧ ∀ j ∈ L, (some i, j, ((L.zip y.1).lookup j).getD 0) ∈ y.2.knows := by
  induction L generalizing z with
  | nil => exact ⟨List.Subset.refl _, nofun⟩
  | cons j L ih =>
    rw [List.mapM_cons, Hop.via_bind]
    refine served_bind (P := fun y => z.knows ⊆ y.2.knows ∧ (some i, j, y.1) ∈ y.2.knows) ?_ fun y u => ?_
    · rw [show (wish (.send s τ j)).via (Wish.real i spare hedge) = Wish.real i spare hedge (.send s τ j) from Common.via_call _ _]
      refine served_bind (real_grows _ _) fun a v => served_bind (real_grows _ _) fun b w => ?_
      exact Pay.bind (n := 0) (m := 0) (P := fun y => b.2.knows ⊆ y.2.knows ∧ (some i, j, y.1) ∈ y.2.knows)
        (.map _ ((Pay.free _).mono le_rfl fun _ _ => ⟨List.subset_cons_self .., List.mem_cons_self⟩)) fun y x => .ret ⟨List.Subset.trans v (List.Subset.trans w x.1), x.2⟩
    rw [Hop.via_bind]
    refine served_bind (ih y.2) fun cs v => .ret ⟨List.Subset.trans u.1 v.1, fun j' m => ?_⟩
    rw [List.zip_cons_cons, List.lookup_cons]
    cases e : j' == j
    · exact v.2 j' ((List.mem_cons.1 m).resolve_left (by simpa using e))
    · cases eq_of_beq e; exact v.1 u.2
theorem desk_known (hG : G.Ok) {q : Desk G} {z : Vault G} (hq : q.Fit (MadeBy z i) i) (spare hedge x) :
    Pay (fun _ => 0) (((q.step i W x).via (Wish.real i spare hedge)).serve ((layered W).link bad i) z) 0
      fun y => z.knows ⊆ y.2.knows ∧ y.1.2.Fit (MadeBy y.2 i) i := by
  have h : Prices (G := G) i (fun _ => 0) (MadeBy z i) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
    refine ⟨fun _ => nofun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | exact le_rfl | (constructor <;> intros <;> exact le_rfl)
  by_cases st : ∀ p τ s, x ≠ .inr (.start p τ s)
  · exact (Pay.both₀ (real_grows _ z) (((((pay_desk h hG hq x).up (m := 0) (by simp [price, rate])).via fun _ => Pay.free _).serve (fun _ _ => Pay.free _) z))).mono le_rfl
      fun y u => ⟨u.1, fit_grows (u.2.1 (.inl st)) u.1⟩
  obtain ⟨p, τ, s, rfl⟩ : ∃ p τ s, x = .inr (.start p τ s) := by simpa using st
  rw [Desk.step]; split
  swap; · exact ⟨List.Subset.refl _, hq⟩
  rename_i x hx
  split_ifs with m
  swap; · exact ⟨List.Subset.refl _, hq⟩
  rw [Hop.via_bind]
  refine served_bind (real_grows _ z) fun u v => ?_
  rw [Hop.via_bind]
  refine served_bind (sends_known spare hedge s τ _ u.2) fun cs w => .ret ⟨List.Subset.trans v w.1, ?_⟩
  have hq' := fit_grows hq (List.Subset.trans v w.1)
  simpa using hq'.put p (l := []) (fun a n => by
    cases n
    refine ⟨⟨m.2.1, nofun, fun v => ⟨v, nofun⟩⟩, fun j => hq'.holds (fun _ => nofun) hx j, fun j n y z e => ?_⟩
    cases e
    have := w.2 j ((mem_sort _).2 n)
    unfold Handle.from; split_ifs <;> exact this) nofun
def AllMade (c : Config (layered W)) : Prop := ∀ i, (c.state i).2.Fit (MadeBy c.shared i) i
theorem known_step (hG : G.Ok) (x) {c : Config (layered W)} (h : AllMade c) : Pay (fun _ => 0) ((model W).answer x c) 0 fun y => AllMade y.2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal k x => rw [Model.answer]; split_ifs; exacts [.map _ ((kem_grows k x _).mono le_rfl fun _ u i => fit_grows (h i) u), .ret h]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) (((layered W).step i run x v (c.state i)).serve ((layered W).link c.log.Corrupt i) c.shared) 0
        fun y => c.shared.knows ⊆ y.2.knows ∧ y.1.2.2.Fit (MadeBy y.2 i) i := by
      dsimp only [layered]
      rw [Common.serve_map]; exact .map _ (desk_known hG (h i) ..)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) (k v) fun ⟨⟨y, s⟩, _⟩ u => .ret fun j => ?_
    by_cases e : j = i
    · subst e; simpa only [update_self] using u.2
    · have := fit_grows (h j) u.1
      rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at this
      exact this
variable {o : (z : Oracle G) → Oracle.Ans G z}
theorem mem_secret {j c} {z : Vault G} (ok : some i = some j ∨ (some i, j, c) ∈ z.knows) {f : Short → Real G α} {u}
    (m : u ∈ (fixed o ((kem (.secret j c) >>= f).serve ((layered W).link bad i) z)).support) : ∃ s, (∀ k ∈ z.secrets.lookup (j, c), s = k) ∧
      u ∈ (fixed o ((f s).serve ((layered W).link bad i) { z with secrets := ((j, c), s) :: z.secrets })).support := by
  replace m : u ∈ (fixed o ((Kem.secret j c).serve (some i) z >>= fun r => (f r.1).serve ((layered W).link bad i) r.2)).support := m
  rw [Kem.serve, if_pos ok, bind_map_left, fixed_bind] at m
  obtain ⟨s, ms, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact ⟨s, fun k e => by rw [Option.mem_def.1 e] at ms; exact (PMF.mem_support_pure_iff ..).1 ms, m⟩
theorem mem_formed {g : Config (layered W)} {j h z u} (ok : (some i, j, h.from i j) ∈ z.knows) (m : u ∈ (formed W o g i j h z).support) : ∃ s s',
    (∀ k ∈ z.secrets.lookup (j, h.from i j), s = k) ∧ (∀ k ∈ (((j, h.from i j), s) :: z.secrets).lookup (i, h.from j i), s' = k) ∧
    u = (fun k => o (.inr (.half s i j h)) k ^^^ o (.inr (.half s' j i h)) k, { z with secrets := ((i, h.from j i), s') :: ((j, h.from i j), s) :: z.secrets }) := by
  obtain ⟨s, a, m⟩ := mem_secret (.inr ok) m
  obtain ⟨s', b, m⟩ := mem_secret (W := W) (o := o) (j := i) (c := h.from j i) (z := { z with secrets := ((j, h.from i j), s) :: z.secrets }) (.inl rfl) m
  exact ⟨s, s', a, b, (PMF.mem_support_pure_iff ..).1 m⟩
theorem sameKey : SameKey := fun G W α o A ok y m i j h ne ⟨r, mr, e⟩ ⟨r', mr', e'⟩ u mu u' mu' => by
  have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : AllMade c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => AllMade y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih => exact Pay.bind (n := 0) (m := 0) (known_step ok x h) fun r u => ih r.1 r.2 u
  have e₀ : (model W).play G.corrupt A = start' W >>= fun z => (A z.1).serve (model W).answer z.2 := by
    simp only [Model.play, start', bind_map_left]
  have start : Pay (fun _ => 0) (start' W) 0 fun y => AllMade y.2 :=
    .map _ (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩)
  have K := (Pay.bind (n := 0) (m := 0) start fun z h => all (A z.1) z.2 h).support o y (e₀ ▸ m)
  obtain ⟨s, s', -, -, rfl⟩ := mem_formed ((K i).2 r mr j h e) mu
  obtain ⟨t, t', a, b, rfl⟩ := mem_formed (by exact (K j).2 r' mr' i h e') mu'
  have n : ((j, h.from i j) == (i, h.from j i)) = false := beq_false_of_ne fun w => ne (congrArg Prod.fst w).symm
  obtain rfl : t = s' := a _ (by simp)
  obtain rfl : t' = s := b _ (by simp only [List.lookup_cons, n]; simp)
  exact funext fun k => Fin.xor_comm ..
end MoulinHelped.Sealed.Keys
