import MoulinHelped.Proof.CallPlan
import MoulinHelped.Proof.CallWireParts
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β ι : Type} {k : Kit G} {n d : ℕ}

def Ends' {Q : Type} {R : Q → Type} (P : β → Prop) : Prog Q R β → Prop
  | .ret b => P b | .draw _ f => ∀ a, Ends' P (f a) | .ask _ f => ∀ y, Ends' P (f y)
theorem Ends'.bind {Q : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Ends' P p)
    (u : ∀ a, P a → Ends' P' (f a)) : Ends' P' (p.bind f) := by
  induction p with
  | ret a => exact u a h
  | draw p f ih => exact fun a => ih a (h a)
  | ask x f ih => exact fun a => ih a (h a)
theorem Ends'.path {g : Fix'} {P : β → Prop} {p : Prog (Vault G) Vault.Reply β} {σ b σ'} (h : Ends' P p) (u : Path k g p σ b σ') : P b := by
  induction p generalizing σ with
  | ret a => exact u.1 ▸ h
  | draw p f ih => obtain ⟨a, -, u⟩ := u; exact ih a (h a) u
  | ask x f ih => obtain ⟨y, σ₁, -, u⟩ := u; exact ih y (h y) u
def Adds (may : Prop) (n d : ℕ) (p : W G β) : Prop := ∀ s : Wires G, s.links.length = n →
  Ends' (fun r : Option β × Wires G => r.1.elim (may ∧ r.2.links.length = n) fun _ => r.2.links.length = n + d) (p s)
variable {may : Prop}
theorem adds_pure (b : β) : Adds may n 0 (pure b : W G β) := fun _ h => h
theorem adds_fail : Adds True n d (failure : W G β) := fun _ h => ⟨trivial, h⟩
theorem adds_down (x : Vault G) : Adds may n 0 (down x) := fun _ h _ => h
theorem adds_bind {p : W G α} {f : α → W G β} (h : Adds may n 0 p) (u : ∀ a, Adds may n d (f a)) : Adds may n d (p >>= f) :=
  fun s e => Ends'.bind (h s e) fun r hr => by
    rcases r with ⟨_ | a, s'⟩
    exacts [hr, u a s' hr]
theorem adds_map {p : W G α} (f : α → β) (h : Adds may n 0 p) : Adds may n 0 (f <$> p) :=
  adds_bind (f := fun a => pure (f a)) h fun _ => adds_pure _
theorem adds_get {f : Wires G → W G β} (u : ∀ s : Wires G, s.links.length = n → Adds may n d (f s)) : Adds may n d (get >>= f) :=
  fun s e => u s e s e
theorem adds_set {s' : Wires G} {f : Unit → W G β} (e : s'.links.length = n) (u : Adds may n d (f ())) : Adds may n d (set s' >>= f) :=
  fun _ _ => u s' e
theorem adds_modify {w : Wires G → Wires G} {f : Unit → W G β} (e : ∀ s, (w s).links.length = s.links.length) (u : Adds may n d (f ())) :
    Adds may n d (modify w >>= f) := fun s h => u (w s) ((e s).trans h)
theorem Ends'.mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Ends' P p) (u : ∀ a, P a → P' a) : Ends' P' p := by
  induction p with
  | ret a => exact u a h
  | draw p f ih => exact fun a => ih a (h a)
  | ask x f ih => exact fun a => ih a (h a)
theorem Adds.grown {p : W G β} (u : Adds False (n + 1) 0 p) (s : Wires G) (e : s.links.length = n + 1) :
    Ends' (fun r : Option β × Wires G => r.1.elim (may ∧ r.2.links.length = n) fun _ => r.2.links.length = n + 1) (p s) :=
  (u s e).mono fun r h => by
    rcases r with ⟨_ | a, s'⟩
    exacts [h.1.elim, h]
theorem adds_get' : Adds may n 0 (get : W G _) := fun _ h => h
theorem adds_modify' {w : Wires G → Wires G} (e : ∀ s, (w s).links.length = s.links.length) : Adds may n 0 (modify w : W G _) :=
  fun s h => (e s).trans h
theorem adds_need (p : Prop) : Adds True n 0 (need' p : W G Unit) := by unfold need'; split_ifs; exacts [adds_pure _, adds_fail]
theorem adds_mapM {f : ι → W G α} (L : List ι) (h : ∀ i, Adds may n 0 (f i)) : Adds may n 0 (L.mapM f) := by
  induction L with
  | nil => exact adds_pure _
  | cons i L ih => rw [List.mapM_cons]; exact adds_bind (h i) fun _ => adds_bind ih fun _ => adds_pure _
theorem adds_filterM {f : ι → W G Bool} (L : List ι) (h : ∀ i, Adds may n 0 (f i)) : Adds may n 0 (L.filterM f) := by
  have (acc : List ι) : Adds may n 0 (List.filterAuxM f L acc) := by
    induction L generalizing acc with
    | nil => exact adds_pure _
    | cons i L ih => rw [List.filterAuxM]; exact adds_bind (h i) fun _ => ih _
  unfold List.filterM; exact adds_bind (this _) fun _ => adds_pure _
theorem adds_ite {c : Prop} [Decidable c] {p q : W G β} (h : Adds may n d p) (h' : Adds may n d q) : Adds may n d (if c then p else q) := by
  split_ifs <;> assumption
theorem adds_entry (l : Link G) (b f) : Adds may n 0 (l.entry b f) := by
  cases f <;> try exact adds_pure _
  unfold Link.entry; dsimp only; split
  exacts [adds_map _ (adds_mapM _ fun _ => adds_down _), adds_map _ (adds_mapM _ fun _ => adds_down _), adds_down _]
theorem adds_message (l : Link G) (b) : Adds may n 0 (l.message b) := adds_map _ (adds_mapM _ fun f => adds_bind (adds_entry _ _ _) fun x => by
  split
  exacts [adds_map _ (adds_mapM _ fun _ => adds_down _), adds_map _ (adds_mapM _ fun _ => adds_down _), adds_pure _])
theorem adds_put (l : Link G) (c x) : Adds may n 0 (l.put c x) := by
  cases x <;> refine adds_modify (fun _ => List.length_set) ?_
  exacts [adds_pure _, adds_message _ _, adds_pure _, adds_pure _]
theorem adds_keyHash (key : KeyInfo) : Adds may n 0 (keyHash key : W G Bytes) :=
  adds_bind (adds_down _) fun _ => adds_bind (adds_down _) fun _ => adds_down _
theorem adds_spoiled (l : Link G) (x) : Adds may n 0 (l.spoiled x) := by
  unfold Link.spoiled
  repeat' first
    | with_reducible first
      | exact adds_pure _ | exact adds_fail | exact adds_down _ | exact adds_need _ | exact adds_put _ _ _ | exact adds_entry _ _ _
      | exact adds_keyHash _ | exact adds_get' | exact adds_modify' fun _ => List.length_set | exact adds_modify' fun _ => rfl
      | refine adds_filterM _ fun _ => ?_ | refine adds_mapM _ fun _ => ?_ | refine adds_map _ ?_ | refine adds_bind ?_ fun _ => ?_
    | split | dsimp only
theorem adds_keyed (l : Link G) (x s) : Adds True n 0 (l.keyed k x s) := by
  unfold Link.keyed Hash
  repeat' first
    | with_reducible first
      | exact adds_pure _ | exact adds_fail | exact adds_down _ | exact adds_need _ | exact adds_put _ _ _ | exact adds_entry _ _ _
      | exact adds_keyHash _ | exact adds_get' | exact adds_modify' fun _ => List.length_set | exact adds_modify' fun _ => rfl
      | refine adds_filterM _ fun _ => ?_ | refine adds_mapM _ fun _ => ?_ | refine adds_map _ ?_ | refine adds_bind ?_ fun _ => ?_
    | split | dsimp only
theorem adds_reply (l : Link G) (c a b) : Adds True n 0 (l.reply k c a b) := by
  have step (x s bad m) (l' : Link G) (u) : Adds True n 0 (stepping l.task c x s a bad m l' u) :=
    adds_bind (adds_ite (adds_bind (adds_down _) fun _ => adds_map _ (adds_down _)) (adds_ite (adds_ite (adds_pure _) (adds_map _ (adds_down _))) (adds_pure _))) fun _ =>
      adds_bind (adds_down _) fun _ => adds_bind (adds_down _) fun _ => adds_bind (adds_down _) fun _ =>
      adds_ite (adds_modify (fun _ => rfl) (adds_put _ _ _)) (adds_put _ _ _)
  have audit (x s bad m rid) (l' : Link G) : Adds True n 0 (auditing l.task c x s a bad m rid l') :=
    adds_ite (adds_bind (adds_down _) (step x s bad m l')) (adds_bind (adds_pure _) (step x s bad m l'))
  have view (x s bad rid) : Adds True n 0 (viewing k c x s a bad l rid) :=
    adds_bind (adds_ite (adds_ite (adds_map _ (adds_down _)) (adds_pure _)) (adds_pure _)) fun m => adds_bind (adds_down _) fun _ =>
    adds_ite (adds_bind (adds_keyed _ _ _) (audit x s bad m rid)) (adds_bind (adds_pure _) (audit x s bad m rid))
  have test (x s) : Adds True n 0 (testing k c x s a l) := adds_bind (adds_spoiled _ _) fun bad =>
    adds_ite (adds_bind (adds_down _) (view x s bad)) (adds_bind (adds_pure _) (view x s bad))
  rw [reply_eq]
  refine adds_bind adds_get' fun s => adds_bind (adds_need _) fun _ => adds_modify (fun _ => List.length_set) ?_
  rcases l.cut a b with _ | x
  · exact adds_fail
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test x s, adds_bind (adds_entry _ _ _) fun _ => adds_bind (adds_need _) fun _ => test x s]
theorem adds_last (l : Link G) (c x) : Adds True n 1 (modify (fun s : Wires G => { s with links := s.links ++ [l] }) >>= fun _ => l.put c x) :=
  fun s e => (adds_put l c x).grown _ (by simp [e])
theorem adds_new (s : Wires G) (e : s.links.length = n) (l : Link G) (c x) :
    Adds True n 1 (set { s with links := s.links ++ [l] } >>= fun _ => l.put c x) := fun _ _ => (adds_put l c x).grown _ (by simp [e])
theorem adds_opening (j data) : Adds True n 1 (startRun k j data) := by
  unfold startRun
  repeat' first
    | with_reducible first
      | exact adds_last _ _ _ | exact adds_pure _ | exact adds_fail | exact adds_down _ | exact adds_need _ | exact adds_put _ _ _ | exact adds_entry _ _ _
      | exact adds_keyHash _ | exact adds_get' | exact adds_modify' fun _ => List.length_set | exact adds_modify' fun _ => rfl
      | refine adds_filterM _ fun _ => ?_ | refine adds_mapM _ fun _ => ?_ | refine adds_map _ ?_ | refine adds_bind ?_ fun _ => ?_
    | split | dsimp only
def bump : (x : ByteMove G) → x.Reply → ℕ → ℕ
  | .start .., y, n | .sign .., y, n => if y.isSome then n + 1 else n
  | _, _, n => n
theorem makes_len {g : Fix'} {x : ByteMove G} {z y z'} (h : Makes k g x z y z') : z'.1.links.length = bump x y z.1.links.length := by
  have zero {p : W G Bytes} {y : Option Bytes} (a : Adds True z.1.links.length 0 p) (h : Path k g (p z.1) z.2 (y, z'.1) z'.2) :
      z'.1.links.length = z.1.links.length := by
    have := (a _ rfl).path h
    rcases y with _ | y
    exacts [this.2, this]
  have one {p : W G Bytes} {y : Option Bytes} (a : Adds True z.1.links.length 1 p) (h : Path k g (p z.1) z.2 (y, z'.1) z'.2) :
      z'.1.links.length = if y.isSome then z.1.links.length + 1 else z.1.links.length := by
    have := (a _ rfl).path h
    rcases y with _ | y
    exacts [this.2, this]
  have same {Y : Type} {p : Prog (Vault G) Vault.Reply Y} {y : Y} (h : Path k g ((·, z.1) <$> p) z.2 (y, z'.1) z'.2) : z'.1 = z.1 :=
    (Ends'.bind (P := fun _ => True) (P' := fun r : Y × Wires G => r.2 = z.1) (by
      clear h; induction p with
      | ret a => trivial
      | draw p f ih => exact ih
      | ask x f ih => exact ih) (f := fun a => .ret (a, z.1)) fun _ _ => rfl).path h
  cases x with
  | ora o => obtain ⟨_, _, -, e, -⟩ := h; exact congrArg (·.2.links.length) e
  | fn f => exact congrArg (·.links.length) (same h)
  | start j data => exact one (adds_opening j data) h
  | committee ρ data =>
    refine zero (p := act k (.committee ρ data)) (adds_get fun s e => adds_bind (adds_down _) fun _ => adds_bind (adds_need _) fun _ => ?_) h
    exact adds_set e (adds_pure _)
  | outside i ct y' a b c d =>
    refine zero (p := act k (.outside i ct y' a b c d)) (adds_get fun s e => adds_bind ?_ fun _ => adds_bind (adds_need _) fun _ => ?_) h
    exacts [by cases y' <;> exact adds_down _, adds_set e (adds_down _)]
  | hedge a b => exact zero (p := act k (.hedge a b)) (adds_bind (adds_down _) fun _ => adds_pure _) h
  | refused c o =>
    refine zero (p := act k (.refused c o)) (adds_bind adds_get' fun s => ?_) h
    split
    · refine adds_bind (adds_need _) fun _ => adds_map _ (adds_mapM _ fun _ => ?_)
      exact adds_down _
    · exact adds_fail
  | reply c a b =>
    refine zero (p := act k (.reply c a b)) (adds_bind adds_get' fun s => ?_) h
    split
    exacts [adds_reply _ _ _ _, adds_fail]
  | abort c =>
    refine zero (p := act k (.abort c)) ?_ h
    unfold act
    repeat' first
      | with_reducible first
        | exact adds_pure _ | exact adds_fail | exact adds_down _ | exact adds_need _ | exact adds_put _ _ _ | exact adds_entry _ _ _
        | exact adds_keyHash _ | exact adds_get' | exact adds_modify' fun _ => List.length_set | exact adds_modify' fun _ => rfl
        | refine adds_filterM _ fun _ => ?_ | refine adds_mapM _ fun _ => ?_ | refine adds_map _ ?_ | refine adds_bind ?_ fun _ => ?_
      | split | dsimp only
  | sign c data =>
    refine one (p := act k (.sign c data)) (adds_get fun s e => ?_) h
    dsimp only; split
    · split
      · refine adds_bind (adds_need _) fun _ => adds_bind (adds_down _) fun _ => adds_bind (adds_down _) fun _ => ?_
        split
        all_goals
          refine adds_bind (adds_down _) fun _ => ?_
          split
          · exact adds_new s e _ _ _
          · exact adds_fail
      · exact adds_fail
    · exact adds_fail
end MoulinHelped.ByteBlame.Road
