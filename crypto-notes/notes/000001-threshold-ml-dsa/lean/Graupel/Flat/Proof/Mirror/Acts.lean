import Graupel.Flat.Proof.Mirror.Hosts
/-! # Flat Graupel: a party's own acts and its requests give the same values -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val avg_le_avg raise)
open Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure avg_map)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type}

/-- The tables of both games, and what the first step fixes. -/
structure Ground (F : Primitives E) (T N : ℕ) (C : Finset Party) where
  (g : Tables) (d : Dealt) (K : Party × Party → Key)
def bareKept (k : Kept E) : Kept E := (k.1, 0)
namespace Ground
variable (G : Ground F T N C) (i : Party) (n : ℕ)
def secrets : Secrets := ⟨i, T, N, G.d.table, F.hash (.sharing G.d.table.toPublished T N), G.d.share C i,
  fun j => G.K (min i j, max i j)⟩
/-- The same, with the share that the layer gives. -/
def shown : Secrets := { G.secrets i with share := G.d.z i }
abbrev Under := (low F T C G.g).σ
def mu (m : Bytes) : Bytes := muOf (fun y => G.g (.inl (.inl (.inner (.inl (.H y)))))) G.d.table.pk m
/-- The first part of the share of the nonce. -/
def y (x : Place E) : Vec 5 Fq := modq (dither C G.g G.d i x).1
/-- Both sides list the same inputs, the last messages below meet Cl, and the commitments are u. -/
def At (Cl : Closed → Prop) (u : Lots) (l : Seen E) (w : G.Under) : Prop := ∃ cl, Cl cl ∧ w = under F T C G.g G.d l cl u
abbrev Tri (I : Seen E → G.Under → Prop) (a : Code E α) (b : Prog (Op E ⊕ Empty) (Two Op.Reply Nothing) β) :=
  Mirror.Tri (left F C G.g (G.secrets i)) (right F T C G.g) I a b
abbrev Par (Cl : Closed → Prop) (u : Lots) (a : Code E α) (b : Prog (Op E ⊕ Empty) (Two Op.Reply Nothing) β) :=
  Mirror.Par (left F C G.g (G.secrets i)) (right F T C G.g) (G.At Cl u) a b
abbrev own : Acts (Call.Ans (E := E)) E := .own (G.secrets i)
abbrev asked : Acts (Two (Op.Reply (E := E)) Nothing) E := .asked F C (G.shown i) n
/-- The mark of step R3. -/
def mark (rid : Digest) (I : Finset Attempt) (μ : Bytes) (view : Digest) (a : Attempt)
    (x : (Kept E × Report × Pick) × Fin P4) : Mark :=
  ⟨rid, I, μ, ⟨view, a, F.hash (.lock (F.hash (.ciphertext (E.value i G.d.table.toTable x.1.1.1.block a.position x.1.2.2.2)))
      fun n => F.hash (.half (E.products G.d.table x.1.1.1.block a.position i x.1.2.2.2 x.1.2.1 x.2 n).2))⟩,
    ⟨view, a, F.hash (.ciphertext (G.d.table.ctResponse x.1.2.2.2))⟩, x.1.1.1.streams, x.1.2.2, x.1.2.1, x.2⟩
variable {G i n} {Cl : Closed → Prop} {u : Lots}
theorem par_of {a : Code E α} {b : Prog (Op E ⊕ Empty) (Two Op.Reply Nothing) β} {P : α → β → Prop} {x y}
    (h : ∀ l, Gives (left F C G.g (G.secrets i)) l a x)
    (h' : ∀ l cl, Gives (right F T C G.g) (under F T C G.g G.d l cl u) b y) (p : P x y) : G.Par i Cl u a b P :=
  .gives (fun l _ ⟨cl, _, e⟩ => ⟨h l, e ▸ h' l cl⟩) p
theorem par_ora (z : Top) : G.Par i Cl u ((G.own i).oracle z) ((G.asked i n).oracle z) Eq :=
  par_of (fun _ => own_ora (.inl z)) (fun _ _ => op_ora (.inl z)) rfl
theorem par_hash (x : HashInput E) :
    G.Par i Cl u ((G.own i).hash x) ((G.asked i n).hash x) fun a b => a = F.hash x ∧ b = F.hash x := by
  rintro l _ X Y ⟨cl, c, rfl⟩ e
  exact (own_hash x X).trans_le ((e _ _ _ _ ⟨⟨rfl, rfl⟩, cl, c, rfl⟩).trans_eq (op_hash x Y).symm)
theorem par_hash' (x : HashInput E) : G.Par i Cl u ((G.own i).hash x) ((G.asked i n).hash x) Eq :=
  (par_hash x).mono fun _ _ e => e.1.trans e.2.symm
theorem hash_then {α' β' : Type} {J} (x : HashInput E) {k : Digest → Code E α'}
    {k' : Digest → Prog (Op E ⊕ Empty) (Two Op.Reply Nothing) β'} (h : G.Tri i (G.At Cl u) (k (F.hash x)) (k' (F.hash x)) J) :
    G.Tri i (G.At Cl u) ((G.own i).hash x >>= k) ((G.asked i n).hash x >>= k') J :=
  (par_hash x).bind fun _ _ e => e.1 ▸ e.2 ▸ h
theorem par_mu (msg : Bytes) : G.Par i Cl u (digest (G.own i).shake G.d.table.pk msg)
    (digest (G.asked i n).shake G.d.table.pk msg) fun a b => a = G.mu msg ∧ b = G.mu msg :=
  .digest (fun _ _ ⟨_, _, e⟩ _ => ⟨own_ora _, e ▸ op_ora _⟩) _ _
theorem par_test (tid j c o) : G.Par i Cl u ((G.own i).test tid j c o) ((G.asked i n).test tid j c o) Eq :=
  par_of (fun _ _ _ => (own_ora (.inr ((tid, j), o)) _ _).map _) (fun _ _ => op_test tid j c o) rfl
theorem par_toss (t tid L o) : G.Par i Cl u ((G.own i).toss t tid L o) ((G.asked i n).toss t tid L o) Eq := by
  refine Par.same (.each_eq fun j => ?_) fun y => ?_
  · split_ifs; exacts [par_test _ _ _ _, .pure rfl]
  · split_ifs; exacts [(par_ora _).map fun _ _ e => congrArg _ e, Par.pure rfl]
variable (hi : i ∉ C) {x : Place E} (mem : i ∈ x.signers)
include hi mem
theorem par_body (t L) : G.Par i Cl u ((G.own i).body t L x) ((G.asked i n).body t L x)
    fun a b => b = (0, a.2) ∧ a.1 = G.y i x :=
  par_of (fun _ _ _ => (own_noise hi _ _ _ _ _).bind ((own_pad hi mem _ _ _ _).map _))
    (fun _ _ _ _ => (op_fix n i t L x _ _).map _) ⟨congrArg (fun v => (0, round14 v)) (add_assoc ..), rfl⟩
theorem par_key (c msg W) : G.Par i Cl u ((G.own i).key x c msg W) ((G.asked i n).key x c msg W) Eq :=
  par_of (fun _ _ _ => (own_noise hi _ _ _ _ _).bind ((own_pad hi mem _ _ _ _).map _))
    (fun _ _ _ _ => (op_opens i x c msg W _ _).map _) (funext fun _ => (add_assoc ..).symm)
theorem par_value (c r o) : G.Par i Cl u ((G.own i).value x c r o) ((G.asked i n).value x c r o) Eq :=
  par_of (fun _ _ _ => (own_noise hi _ _ _ _ _).bind ((own_pad hi mem _ _ _ _).map _))
    (fun _ _ _ _ => (op_tell i x c r o _ _).map _) (add_assoc ..).symm
theorem par_response (m : Mark) (keep : ∀ cl, Cl cl → Cl ((i, x.signers, m) :: cl)) :
    G.Par i Cl u ((G.own i).response x (G.y i x) m) ((G.asked i n).response x 0 m) Eq := by
  rintro l _ X Y ⟨cl, c, rfl⟩ e
  have a : Gives (left F C G.g (G.secrets i)) l ((G.own i).response x (G.y i x) m) _ := fun _ _ =>
    (yields_matrices x (fun z => own_ora (.inl (.inner z)) _ _) m).bind ((own_noise hi _ _ _ _ _).bind
      ((own_noise hi _ _ _ _ _).bind ((own_pad hi mem _ _ _ _).bind ((own_pad hi mem _ _ _ _).bind (.pure _)))))
  refine (a.val X).trans_le (le_of_le_of_eq (e _ _ _ _ ⟨?_, _, keep cl c, rfl⟩) ((val_map ..).trans (op_close i x m _)).symm)
  refine Prod.ext (funext fun π => ?_) (funext fun j => (add_assoc ..).symm)
  by_cases b : π.val < lockLength #x.signers
  · exact (if_pos b).trans (Eq.trans ((add_assoc ..).symm.trans (congrArg (· + _ + _) (if_pos b).symm)) (if_pos b).symm)
  · exact (if_neg b).trans (if_neg b).symm
omit mem
theorem par_tell (view a) (v : Kept E × Report × Pick) (mem : i ∈ v.1.1.signers) :
    G.Par i Cl u ((G.own i).tell (G.secrets i) view a v) ((G.asked i n).tell (G.shown i) view a (bareKept v.1, v.2)) Eq :=
  (par_hash' _).same fun _ => par_value hi mem _ _ _
theorem par_close (rid I μ view a) (v : (Kept E × Report × Pick) × Fin P4) (mem : i ∈ v.1.1.1.signers)
    (y : v.1.1.2 = G.y i v.1.1.1) (keep : ∀ cl, Cl cl → Cl ((i, v.1.1.1.signers, G.mark i rid I μ view a v) :: cl)) :
    G.Par i Cl u ((G.own i).close (G.secrets i) rid I μ view a v)
      ((G.asked i n).close (G.shown i) rid I μ view a ((bareKept v.1.1, v.1.2), v.2))
      fun p q => q = id p ∧ p.1 = G.mark i rid I μ view a v := by
  obtain ⟨⟨⟨x, z⟩, r, o⟩, v'⟩ := v
  obtain rfl : z = G.y i x := y
  refine hash_then _ (Par.bind (.each fun _ => par_hash _) fun h h' e => ?_)
  obtain rfl : h = _ := funext fun k => (e k).1
  obtain rfl : h' = _ := funext fun k => (e k).2
  exact hash_then _ (hash_then _ ((par_response hi mem _ keep).map fun _ _ e => ⟨congrArg _ e.symm, rfl⟩))
theorem tri_commit {h} (e : handle n = some h) (new : u h = .new) (t string tid) :
    G.Tri i (G.At Cl u) ((G.own i).commit t string tid) ((G.asked i n).commit t string tid)
      fun a b l w => b = (0, a.2) ∧ G.At Cl (setAt u h (.sealed a.1)) l w := by
  rintro l _ X Y ⟨cl, c, rfl⟩ k
  refine ((val_bind ..).trans (own_opener hi ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (op_coin e new ..)).symm)
  refine avg_le_avg fun o _ => ((val_map ..).trans ((own_ora _).val _)).trans_le (k _ _ _ _ ⟨rfl, cl, c, rfl⟩)
omit hi
theorem tri_reveal {h o} (e : handle n = some h) (sealed : u h = .sealed o) (t tid L) :
    G.Tri i (G.At Cl u) ((G.own i).reveal t tid L o) ((G.asked i n).reveal t tid L 0)
      fun a b l w => b = a ∧ G.At Cl (setAt u h .opened) l w := by
  rintro l _ X Y ⟨cl, c, rfl⟩ k
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (op_reveal e sealed ..)).symm)
  exact k o o _ _ ⟨rfl, cl, c, rfl⟩
end Ground
end Graupel.Flat.Mirror
