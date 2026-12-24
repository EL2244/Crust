import MoulinMajority.Sealed.Identify.Witness.RunBase
import MoulinMajority.Sealed.Witness.Late
/-! # Rounds of the coordinator with honest parties -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave
open MoulinMajority.Sessions (types Mac)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G} {a : Answer G} {z : Request (types G V)} {h : Held G} {σ : Bool} {c c' : Config (layered D)}
  {K : Party G × Party G → Dig} {dec : Bytes → Inner G} {th : Dig} {d : ℕ} {w : Party G → Word G} {b : Party G → Message G} {y : Party G → Party G → Mac} {t : Task G}

/-- The code can end with the value v, and it keeps the list of processes. -/
def Ends (o : Tables G) (a : Answer G) (z : Request (types G V)) (p : Coordinator D α) (h : Held G) (σ : Bool) (c : Config (layered D)) (v : α) (σ' : Bool)
    (c' : Config (layered D)) : Prop := ∃ h', Goes o (calm D a z) p h (σ, c) v h' (σ', c') ∧ h'.procs = h.procs
theorem Ends.bind {p : Coordinator D α} {f : α → Coordinator D β} {v v' σ' σ'' c''} (u : Ends o a z p h σ c v σ' c')
    (u' : ∀ h', h'.procs = h.procs → Ends o a z (f v) h' σ' c' v' σ'' c'') : Ends o a z (p >>= f) h σ c v' σ'' c'' :=
  let ⟨h₁, g₁, e₁⟩ := u; let ⟨h₂, g₂, e₂⟩ := u' h₁ e₁; ⟨h₂, g₁.bind g₂, e₂.trans e₁⟩
theorem Finds.ends {p : Coordinator D α} {v} (u : Finds o (calm D a z) p v) : Ends o a z p h σ c v σ c := ⟨h, u _ _, rfl⟩
theorem Finds.next {p : Coordinator D α} {f : α → Coordinator D β} {v v' σ' c'} (u : Finds o (calm D a z) p v) (u' : Ends o a z (f v) h σ c v' σ' c') :
    Ends o a z (p >>= f) h σ c v' σ' c' := let ⟨h₂, g₂, e₂⟩ := u'; ⟨h₂, (u _ _).bind g₂, e₂⟩
theorem Ends.pure (v : α) : Ends o a z (pure v) h σ c v σ c := (Finds.pure v).ends
theorem Ends.map {p : Coordinator D α} (f : α → β) {v σ'} (u : Ends o a z p h σ c v σ' c') : Ends o a z (f <$> p) h σ c (f v) σ' c' :=
  let ⟨h₁, g₁, e₁⟩ := u; ⟨h₁, g₁.map f, e₁⟩
theorem Goes.ends {p : Coordinator D α} {v σ'} (u : Goes o (calm D a z) p h (σ, c) v h (σ', c')) : Ends o a z p h σ c v σ' c' := ⟨h, u, rfl⟩
theorem Ends.modify {f : Held G → Held G} (u : (f h).procs = h.procs) : Ends o a z (modify f) h σ c () σ c := ⟨_, .modify f, u⟩
theorem ask_calm {v : Seen G V} (n : ¬ (σ = false ∧ h.procs ≠ [] ∧ v.task = none ∧ v.salt = none ∧ ∀ j, v.given j = none)) (s : v.salt = none) :
    Goes o (calm D a z) (askCorrupt v) h (σ, c) a h (σ, c) := by
  show _ ∈ (fixed o ((Prog.serve _ ((calm D a z).act (h, v) σ) c >>= _) >>= _)).support
  rw [show (calm D a z).act (h, v) σ = pure (a, σ) from if_neg n, s]
  exact (PMF.mem_support_pure_iff ..).2 rfl
theorem ask_salt (x : Shot G) (u : Dig) : Goes o (calm D a z) (askCorrupt { salt := some x }) h (σ, c) { a with salt := u } h (σ, c) := by
  show _ ∈ (fixed o ((Prog.serve _ ((calm D a z).act (h, { salt := some x }) σ) c >>= _) >>= _)).support
  simp only [calm]
  rw [if_neg fun v => nomatch v.2.2.2.1]
  exact (PMF.mem_support_bind_iff ..).2 ⟨u, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem ask_approve (ne : h.procs ≠ []) (e : ran o (each G.n fun i => Sealed.tell D i 1 (.inl (.sign z))) c = (w, c')) :
    Goes o (calm D a z) (askCorrupt {}) h (false, c) a h (true, c') := by
  show _ ∈ (fixed o ((Prog.serve _ ((calm D a z).act (h, {}) false) c >>= _) >>= _)).support
  simp only [calm]
  rw [if_pos ⟨trivial, ne, trivial, trivial, fun _ => trivial⟩, LawfulMonad.bind_assoc, fixed_then]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((a, true), c'), ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩
  have := eval_mem o (Prog.serve (model D).answer ((fun _ => (a, true)) <$> each G.n fun i => Sealed.tell D i 1 (.inl (.sign z))) c)
  rwa [show Hop.eval o _ = ran o _ c from rfl, ran_map, e] at this
attribute [local irreducible] Goes
theorem ends_gather (hC : G.corrupt = ∅) (hm : a.mute = ∅) {v : Seen G V} (n : v.task ≠ none ∨ ∃ j, v.given j ≠ none) (s : v.salt = none) (opens) {x : Party G → Order G V}
    (e : ran o (each G.n fun j => Sealed.tell D j 0 (.inr (x j))) c = (w, c')) : Ends o a z (gather univ v opens x) h σ c w σ c' := by
  have no {h : Held G} {y} : ¬ (σ = false ∧ h.procs ≠ [] ∧ ({ v with said := y } : Seen G V).task = none ∧ ({ v with said := y } : Seen G V).salt = none ∧
      ∀ j, ({ v with said := y } : Seen G V).given j = none) := fun u => n.elim (· u.2.2.1) fun ⟨j, m⟩ => m (u.2.2.2.2 j)
  unfold gather
  refine (ask_calm (v := v) (fun u => no (y := v.said) u) s).ends.bind fun _ _ => ?_
  simp only [hm, hC, sdiff_empty, mem_univ, if_true]
  refine Ends.bind (σ' := σ) (Goes.ends (goes_tells (B := calm D a z) (s := (σ, c)) (fun j => j) x e)) fun _ _ => ?_
  refine (ask_calm (v := { v with said := w }) no s).ends.bind fun _ _ => ?_
  refine (Ends.modify rfl).bind fun _ _ => ?_
  simp only [hm, notMem_empty, if_false]
  exact .pure _
theorem ends_give (hC : G.corrupt = ∅) (hm : a.mute = ∅) (j₀ : Party G) (opens) {x : Party G → Input G V} (e : ran o (toAll D 0 x) c = (w, c')) :
    Ends o a z (give univ opens (fun _ => 0) x) h σ c w σ c' := ends_gather hC hm (.inr ⟨j₀, by simp⟩) rfl opens e
theorem sorted_empty {s S : Finset (Party G)} {due} (u : ∀ j, due j (w j) ∧ w j ≠ .nothing ∧ ∀ i, w j ≠ .complaint i) : ¬ (sorted s S w due).Nonempty := by
  rintro (m | m | m | m)
  · exact m (List.filter_eq_nil_iff.2 fun j _ => by simp [(u j).1])
  · refine m (List.filterMap_eq_nil_iff.2 fun j _ => ?_)
    split
    exacts [((u j).2.2 _ ‹_›).elim, rfl]
  · refine m (List.filter_eq_nil_iff.2 fun j _ => ?_)
    have := (u j).2.1
    cases e : w j <;> simp_all
  · cases m
/-- The inputs that follow the words w with the messages b and tags y. -/
def inputs (o : Tables G) (K : Party G × Party G → Dig) (t : Task G) (sp : Bool) (r : Broadcast G) (th : Dig) (d : ℕ) (b : Party G → Message G) (y : Party G → Party G → Mac) :
    Dig × (Party G → Input G V) :=
  let sum (i : Party G) : Option Mark := if d = 1 then none else some (dueAt o K .view th univ i)
  let list (i : Party G) : Dig := o (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sum i))))
  (o (.inr (.hash (.view th (common t sp b r) list))), fun i => .reply (common t sp b r) (handedTo t sp b i) (fun j => y j i) (sum i) list)
theorem relay_split (ca : Carried o K dec th d w b y) {sp r x'} (e : ran o (relay D dec t sp r (th, w)) c = (x', c')) :
    x'.1 = (inputs (V := V) o K t sp r th d b y).1 ∧ ran o (toAll D 0 (inputs o K t sp r th d b y).2) c = (x'.2, c') := by
  obtain ⟨sd, sd', op⟩ := ca.opened (D := D) c
  let sm (i : Party G) : Option Mark := if w i matches .sealed _ then some (sumFor w i) else none
  have hsum : sm = fun i => if d = 1 then none else some (dueAt o K .view th univ i) := funext fun i => by
    by_cases hd : d = 1
    · obtain ⟨⟨u, v, e⟩, -⟩ := (if_pos hd).mp (ca i); simp only [sm, e, hd, if_true]; rfl
    · obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp (ca i)
      rw [if_neg hd, ← ca.sum hd]; simp only [sm]; rw [if_pos (by rw [e])]
  have key : ran o (relay D dec t sp r (th, w)) c = ran o (toAll D 0 (fun i => .reply (common t sp b r) (handedTo t sp b i) (fun j => y j i)
      (sm i) fun i => o (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sm i))))) >>= fun w' => pure ((o (.inr (.hash (.view th (common t sp b r) fun i =>
          o (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sm i))))))) : Dig), w')) c := by
    unfold relay
    rw [ran_then o (ran_each o op), ran_then o (ran_each o (v := fun i => o (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sm i))))) fun i => ran_point ..),
      ran_then o (ran_point ..)]
    rfl
  rw [key, hsum, ran_bind] at e
  cases e
  exact ⟨rfl, rfl⟩
theorem finds_wrap (k : t.slots = 0) {r : Record G} (e : r.th = th) {m : Party G → Inner G × Option Mark} {sd : Party G → ℕ → Option Pair}
    {sd' : Party G → Fin 64 → Option Dig}
    (hm : ∀ j, m j = (({ b j with seeds := sd j }, sd' j, y j), if d = 1 then none else some (dueAt o K .view th univ j))) (sp r₀) :
    Finds o (calm D a z) (r.wrap univ m (replyTo t sp (fun j => (m j).1.1) r₀)) ({ r with
      th := (inputs (V := V) o K t sp r₀ th d b y).1, log.rounds := r.log.rounds ++ [(fun j => (m j).1.1, replyTo t sp (fun j => (m j).1.1) r₀)] },
      (inputs o K t sp r₀ th d b y).2) := by
  obtain rfl : m = _ := funext hm
  have br : (replyTo t sp (fun j => ({ b j with seeds := sd j } : Message G)) r₀).broadcast = common t sp b r₀ := by simp only [replyTo, if_pos k]; rfl
  unfold Record.wrap
  subst e
  simp only [mem_univ, if_true, br]
  refine (Finds.each (v := fun i => o (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (if d = 1 then none else some (dueAt o K .view r.th univ i))))))
    fun j => .point _).bind ((Finds.point _).bind ?_)
  unfold inputs; rw [← br]
  exact .pure _
/-- A sealed round opens. -/
theorem ends_opened (hδ : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (ca : Carried o K dec th d w b y) (hd : d ≠ 1) {r : Record G} (e : r.th = th)
    {last : Party G → Prop} (nl : ∀ j, ¬ last j) (p) : ∃ (sd : Party G → ℕ → Option Pair) (sd' : Party G → Fin 64 → Option Dig),
    Ends o a z (r.opened (fun _ _ _ m => some (dec m)) t univ last p w) h σ c
      (.inr fun j => (({ b j with seeds := sd j }, sd' j, y j), some (dueAt o K .view th univ j))) σ c ∧ (∀ j k, (sd' j k).isSome = ((b j).seeds k).isSome) ∧
    ∀ h, Ends o a z (r.opened (fun _ _ _ m => some (dec m)) t univ last p w) h σ c
      (.inr fun j => (({ b j with seeds := sd j }, sd' j, y j), some (dueAt o K .view th univ j))) σ c := by
  choose hs m sd e₁ e₂ e₃ e₄ using fun j => (if_neg hd).mp (ca j)
  have sum (i) : total ((others univ i).map (markIn univ w · i)) = dueAt o K .view th univ i := by
    refine congrArg total (List.map_congr_left fun j u => ?_)
    have : j ≠ i := (mem_erase.1 ((mem_sort _).1 u)).1
    simp only [markIn, e₁ j, Word.closed]
    rw [lookup_zip (l := others univ j) _ ((mem_sort _).2 (mem_erase.2 ⟨this.symm, mem_univ _⟩))]; rfl
  have un (h) : Ends o a z (unwrapped .view th univ t.parties last p w) h σ c (.inr fun i => (m i, dueAt o K .view th univ i)) σ c := by
    unfold unwrapped
    dsimp only
    rw [if_neg (sorted_empty fun j => by
      rw [e₁ j]; exact ⟨⟨_, rfl, by simp, by simp [e₃ j, nl j], by simp [under]⟩, nofun, nofun⟩)]
    refine (Ends.modify rfl).bind fun _ _ => (Finds.each (v := fun i => List.replicate 48 0 ++ m i) fun i => ?_).next
      ((Finds.each (v := fun _ => []) fun i => ?_).next ?_)
    · have := (Finds.point (o := o) (B := calm D a z) (.cover .view (dueAt o K .view th univ i) th i)).map (under · (Word.closed (w i)).2.2)
      rw [if_pos (mem_univ _), sum]
      rwa [show under (o (.inr (.cover .view (dueAt o K .view th univ i) th i))) (Word.closed (w i)).2.2 = List.replicate 48 0 ++ m i by
        rw [e₁ i]; exact under_under ..] at this
    · rw [if_neg fun u => nl i u.2]; exact .pure _
    · have : ({i ∈ univ | (List.replicate 48 0 ++ m i).take 48 ≠ List.replicate 48 0} : Finset (Party G)) = ∅ := filter_eq_empty_iff.2 fun i _ => by simp
      simp only [this, filter_empty, sort_empty, ne_eq, not_true, if_false, if_true, sum, List.drop_left' (List.length_replicate (n := 48) (a := (0 : Fin 256)))]
      exact .pure _
  suffices all : ∀ h, Ends o a z (r.opened (fun _ _ _ m => some (dec m)) t univ last p w) h σ c (.inr fun j => (({ b j with
      seeds := fun k => if u : k < 64 then (sd j ⟨k, u⟩).map fun _ => 0 else none }, sd j, y j), some (dueAt o K .view th univ j))) σ c from ⟨_, sd, all h, e₄, all⟩
  intro h
  unfold Record.opened
  rw [e]
  refine (un h).bind fun h' _ => ?_
  dsimp only
  rw [if_neg (by simp)]
  refine (Finds.map _ (Finds.each fun j => ?_)).ends
  simp only [mem_univ, if_true, Option.getD_some, e₂ j]
  refine Finds.bind (Finds.each (v := fun k => (sd j k).map fun _ => 0) fun k => ?_) (.pure _)
  cases sd j k with
  | none => exact .pure _
  | some u => exact hδ u r.rid r.salt j k ▸ ((Finds.point (.dither u r.rid r.salt j k)).map (ditherAt j)).map some
end MoulinMajority.Sealed.Identify
