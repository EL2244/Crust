import Ogive.Statement.Pairs.Bound
import Ogive.Proof.Plan.Terms
import Ogive.Proof.Shared.Countable
/-! # Two pairs: names for the hidden values

B is the group whose team lacks u, and A is the other one. Handles name the keys, streams, link values, commitments, shifts and shut chain values of B. -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common
variable {slots : Bool} {Γ : Setting}
abbrev Ora (slots : Bool) (Γ : Setting) := Ogive.Ora (.pairs slots) Γ
abbrev Point (slots : Bool) (Γ : Setting) := Ogive.Point (.pairs slots) Γ
abbrev onH (x : Point slots Γ) : Ora slots Γ := .inr (.inl x)
abbrev onF (x : Keyed Γ) : Ora slots Γ := .inr (.inr x)
/-- The places of B and of A, and the partner of a place. -/
abbrev inB (Γ : Setting) (b : Fin 2) : Fin 4 := seat (hidden Γ) b
abbrev inA (Γ : Setting) (b : Fin 2) : Fin 4 := seat (hidden Γ + 1) b
def partner (p : Fin 4) : Fin 4 := ![1, 0, 3, 2] p

/-- A shut chain value: the first one under a false coin, the one behind the first joint pass, or a later one. -/
inductive Node | first | root (ch : Hash) (k : ℕ) | next (c : Node) (flag : Bool) (k : ℕ)
def Node.size : Node → ℕ | first | root .. => 0 | next c .. => c.size + 1
/-- What a link key serves. -/
inductive Under | across (d₁ : Hash) | start (d : Hash) | key (d : Hash) (k : ℕ) (b : Bool)
def Under.at (lk : Key) : Under → Point slots Γ | across d => .across lk d | start d => .start lk d | key d k b => .key lk d k b
def Under.digest : Under → Hash | across d | start d | key d .. => d
def Under.read (lk : Key) : Under → Code slots Γ Key | across d => H (.across lk d) | start d => H (.start lk d) | key d k b => H (.key lk d k b)

/-- under serves the link key of the place l plus δ. A chain value in sho and slo is open (inl) or shut (inr). -/
inductive Hd (slots : Bool) (Γ : Setting)
  | key (G : Finset Γ.Party) (pid : Hash) | tok (pid : Hash) (a K : ℕ) (i : Γ.Party) | gate (l m : Γ.Party) (ct : Hash) | pad (l m : Γ.Party) (pid : Hash)
  | tag (pid : Hash) (a K : ℕ) (i : Γ.Party) | str (pid : Hash) (S : Seats slots Γ) (x : Use Γ)
  | under (pid : Hash) (S : Seats slots Γ) (l : Fin 4) (δ : Key) (x : Under) | com (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ)
  | shf (pid : Hash) (S : Seats slots Γ) (d₁ : Hash) (κ : Key) (k : ℕ) | ch (pid : Hash) (S : Seats slots Γ) (d : Hash) (c : Node)
  | sho (pid : Hash) (S : Seats slots Γ) (d : Hash) (c : Hash ⊕ Node) (k : ℕ)
  | bod (pid : Hash) (S : Seats slots Γ) (d : Hash) (c : Node) (p : Fin 4) (x : Key)
  | slo (pid : Hash) (S : Seats slots Γ) (d : Hash) (c : Hash ⊕ Node) (k : ℕ) (p : Fin 4) (x : Key)
namespace Hd
abbrev V : Hd slots Γ → Type
  | key .. | pad .. | under .. | sho .. => Key | tok .. | ch .. => Hash | gate .. | tag .. => Salt | str _ _ x => x.Ans
  | com .. => Hash × Pads Γ | shf .. => Option (Vec 5 ℤ) | bod .. => ZMod 2 × Key | slo .. => Slot
def law : (h : Hd slots Γ) → PMF h.V
  | str _ _ x => x.law | com .. => commitLaw Γ | shf .. => Γ.D.shift
  | key .. | pad .. | under .. | sho .. | tok .. | ch .. | gate .. | tag .. | bod .. | slo .. => unif _
/-- The handles that read cells of their own in the late world. -/
def own : Hd slots Γ → Bool
  | str _ _ (.nonce ..) | str _ _ (.accept _) | str _ _ (.fill ..) | com .. | shf .. | ch .. | sho _ _ _ (.inr _) _ | bod .. | slo _ _ _ (.inr _) .. => true
  | _ => false
def depth : Hash ⊕ Node → ℕ := Sum.elim (fun _ => 0) Node.size
def rank : Hd slots Γ → ℕ
  | key .. | tok .. | gate .. | pad .. => 0 | tag .. | str .. => 1 | under .. | com .. => 2 | shf .. => 3
  | ch _ _ _ c => 3 + c.size | bod _ _ _ c .. => 4 + c.size | sho _ _ _ c _ => 4 + depth c | slo _ _ _ c .. => 5 + depth c
variable (pid : Hash) (S : Seats slots Γ) (d : Hash)
/-- The four values that the piece of B adds, the four inputs of its first chain value, and the keys of both places of A. -/
def pieces : List (Hd slots Γ) := [str pid S (.half d (S (inB Γ 0))), str pid S (.half d (S (inB Γ 1))),
  under pid S (inA Γ 0) 0 (.across d), under pid S (inA Γ 1) 0 (.across d)]
def starts : List (Hd slots Γ) := [str pid S (.mate d (S (inB Γ 0))), str pid S (.mate d (S (inB Γ 1))),
  under pid S (inA Γ 0) 0 (.start d), under pid S (inA Γ 1) 0 (.start d)]
def keys (k : ℕ) (b : Bool) : List (Hd slots Γ) := [under pid S (inA Γ 0) 0 (.key d k b), under pid S (inA Γ 1) 0 (.key d k b)]
def prior (c : Hash ⊕ Node) : List (Hd slots Γ) := c.elim (fun _ => []) fun c => [ch pid S d c]
def needs : Hd slots Γ → List (Hd slots Γ)
  | key .. | tok .. | gate .. | pad .. => [] | tag pid a K i => [tok pid a K i] | str pid S _ => [key (S.group (hidden Γ)) pid]
  | under pid S l .. => [str pid S (.link (S l))] | com pid S p a K => [tag pid a K (S p)] | shf pid S d₁ .. => pieces pid S d₁
  | ch pid S d .first => starts pid S d | ch pid S d (.root _ k) => keys pid S d k false
  | ch pid S d (.next c f k) => ch pid S d c :: if f then keys pid S d k false else []
  | sho pid S d c k => prior pid S d c ++ keys pid S d k true | bod pid S d c .. => [ch pid S d c]
  | slo pid S d c k .. => prior pid S d c ++ [sho pid S d c k]
end Hd
abbrev Vals (slots : Bool) (Γ : Setting) := (h : Hd slots Γ) → h.V
section
variable (v : Vals slots Γ) (pid : Hash) (S : Seats slots Γ) (d : Hash)
/-- The piece of B, both keys for a place and a bit, and a chain value. -/
def piece : Key := v (.str pid S (.half d (S (inB Γ 0)))) + v (.str pid S (.half d (S (inB Γ 1)))) +
  v (.under pid S (inA Γ 0) 0 (.across d)) + v (.under pid S (inA Γ 1) 0 (.across d))
def keysAt (k : ℕ) (b : Bool) : Key × Key := (v (.under pid S (inA Γ 0) 0 (.key d k b)), v (.under pid S (inA Γ 1) 0 (.key d k b)))
def chainAt (c : Hash ⊕ Node) : Hash := c.elim id fun c => v (.ch pid S d c)
end
/-- The coin with the piece κ of A and the piece x of B. -/
def coinWith (Γ : Setting) (κ x : Key) : Fin 2 → Key := update (fun _ => κ) (hidden Γ) x
def Hd.point (h : Hd slots Γ) (v : Vals slots Γ) : Ora slots Γ := match h with
  | key G pid => onF (.pool G pid) | tok pid a K i => onH (.token pid a K i) | gate l m ct => onF (.gate l m ct) | pad l m pid => onF (.link l m pid)
  | tag pid a K i => onF (.tag i (v (tok pid a K i))) | str pid S x => onH (.stream (v (key (S.group (hidden Γ)) pid)) pid (S.group (hidden Γ)) x)
  | under pid S l δ x => onH (x.at (v (str pid S (.link (S l))) + δ)) | com pid S p a K => onH (.commit pid a K (S p) (v (tag pid a K (S p))))
  | shf pid S d₁ κ k => onH (.shift (coinWith Γ κ (piece v pid S d₁)) d₁ k)
  | ch pid S d .first => onH (.begin d (S.group (hidden Γ)) (v (str pid S (.mate d (S (inB Γ 0)))), v (str pid S (.mate d (S (inB Γ 1)))))
      (v (under pid S (inA Γ 0) 0 (.start d)), v (under pid S (inA Γ 1) 0 (.start d))))
  | ch pid S d (.root x k) => onH (.chain x true (keysAt v pid S d k false))
  | ch pid S d (.next c f k) => onH (.chain (v (ch pid S d c)) f (if f then keysAt v pid S d k false else 0))
  | sho pid S d c k => onH (.shows (chainAt v pid S d c) (keysAt v pid S d k true)) | bod pid S d c p x => onH (.body (v (ch pid S d c)) (S p) x)
  | slo pid S d c k p x => onH (.slot (chainAt v pid S d c) (v (sho pid S d c k)) (S p) x)

/-! ## Looks, tests and marks -/
/-- What shows of hidden values: the digest and the padded parts of a block, whether a draw fails, the value of a nonce, a flag, a response, sd under a gate, and
a link string. -/
inductive Look (slots : Bool) (Γ : Setting)
  | sent (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ) | fails (pid : Hash) (S : Seats slots Γ) (j : ℕ) | value (pid : Hash) (S : Seats slots Γ) (j : ℕ)
  | flag (pid : Hash) (S : Seats slots Γ) (j : ℕ) (c : Rime.Challenge) | resp (pid : Hash) (S : Seats slots Γ) (j : ℕ) (c : Rime.Challenge)
  | salted (pid : Hash) (a K : ℕ) (i l : Γ.Party) (ct : Hash) | string (pid : Hash) (S : Seats slots Γ) (p : Fin 4)
abbrev Look.Y : Look slots Γ → Type
  | sent .. => Hash × Option (Fin 64 → Γ.ρ.Half) | fails .. | flag .. => Bool | value .. => Γ.ρ.Value | resp .. => Vec 5 ℤ | salted .. => Salt | string .. => Key
def Look.reads : Look slots Γ → List (Hd slots Γ)
  | sent pid S p a K => .com pid S p a K :: ((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => .str pid S (.nonce pid (a + t))
  | fails pid S j | value pid S j | resp pid S j _ => [.str pid S (.nonce pid j)] | flag pid S j _ => [.str pid S (.nonce pid j), .str pid S (.accept j)]
  | salted pid a K i l ct => [.tag pid a K i, .gate l i ct] | string pid S p => [.str pid S (.link (S (mateOf p))), .pad (S p) (S (mateOf p)) pid]
variable (A : Mat) (s : Pair)
/-- The part of the place p, from a nonce of B. -/
def partFrom (y : Option Pair) (p : Fin 4) : Γ.ρ.Half := Γ.ρ.part (.pairs slots) (update 0 (hidden Γ) (Γ.ρ.value (image A (y.getD 0)))) p
def nonceAt (v : Vals slots Γ) (pid : Hash) (S : Seats slots Γ) (j : ℕ) : Option Pair := Γ.D.nonce A (v (.str pid S (.nonce pid j)))
def Look.view : (b : Look slots Γ) → Vals slots Γ → b.Y
  | sent pid S p a K, v => ((v (.com pid S p a K)).1, (padsOf K (v (.com pid S p a K)).2).map fun pad =>
      below K fun t => partFrom (slots := slots) A (nonceAt A v pid S (a + t)) p + pad t)
  | fails pid S j, v => (nonceAt A v pid S j).isNone | value pid S j, v => Γ.ρ.value (image A ((nonceAt A v pid S j).getD 0))
  | flag pid S j c, v => Γ.ρ.accept s c ((nonceAt A v pid S j).getD 0) (v (.str pid S (.accept j)))
  | resp pid S j c, v => ((nonceAt A v pid S j).getD 0).1 + scale c s.1
  | salted pid a K i l ct, v => v (.tag pid a K i) + v (.gate l i ct)
  | string pid S p, v => v (.str pid S (.link (S (mateOf p)))) + v (.pad (S p) (S (mateOf p)) pid)
/-- The test of a coin before its list opens, and of a showing. -/
inductive Test (slots : Bool) (Γ : Setting)
  | coin (pid : Hash) (S : Seats slots Γ) (d₁ : Hash) (x : Key) | shown (pid : Hash) (S : Seats slots Γ) (d : Hash) (c : Hash ⊕ Node) (k : ℕ) (x : Key)
def Test.uses : Test slots Γ → List (Hd slots Γ) | coin pid S d₁ _ => Hd.pieces pid S d₁ | shown pid S d c k _ => [.sho pid S d c k]
def Test.Holds : Test slots Γ → Vals slots Γ → Prop
  | coin pid S d₁ x, v => x = piece v pid S d₁ | shown pid S d c k x, v => x = v (.sho pid S d c k)
/-- The digests that must stay apart. -/
def markOf : (z : Ora slots Γ) → z.Ans → Option (Bytes ⊕ Hash)
  | .inl _, o => some (.inl (take 64 o)) | .inr (.inl (.commit ..)), x => some (.inr x.1)
  | .inr (.inl (.pool ..)), x | .inr (.inl (.token ..)), x | .inr (.inl (.content ..)), x | .inr (.inl (.list ..)), x | .inr (.inl (.opened ..)), x
  | .inr (.inl (.begin ..)), x | .inr (.inl (.chain ..)), x => some (.inr x)
  | _, _ => none
def Hd.stamp : (h : Hd slots Γ) → h.V → Option (Bytes ⊕ Hash)
  | com .., x => some (.inr x.1) | tok .., x | ch .., x => some (.inr x) | _, _ => none
theorem Hd.same (h : Hd slots Γ) (v : Vals slots Γ) : (h.point v).Ans = h.V := by
  rcases h with _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _ | _ | _⟩ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _ <;> rfl
variable (slots Γ) in
def terms : Terms where
  Z := Ora slots Γ
  W := Ogive.Ora.Ans
  ν := Ogive.Ora.law
  H := Hd slots Γ
  V := Hd.V
  μ := Hd.law
  own := Hd.own
  rank := Hd.rank
  needs := Hd.needs
  point := Hd.point
  L := Look slots Γ
  Y := Look.Y
  reads := Look.reads
  view := Look.view A s
  T := Test slots Γ
  uses := Test.uses
  holds := Test.Holds
  D := Bytes ⊕ Hash
  mark := markOf
  stamp := Hd.stamp
  countable := inferInstance
  rank_lt h d m := by
    rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
      simp only [Hd.needs, Hd.pieces, Hd.starts, Hd.keys, Hd.prior, Sum.elim_inl, Sum.elim_inr, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false, if_true, Bool.false_eq_true, if_false] at m <;>
      (try rcases m with rfl | rfl | rfl | rfl) <;> simp only [Hd.rank, Hd.depth, Node.size, Sum.elim_inl, Sum.elim_inr] <;> omega
  same := Hd.same
  law h v := by rcases h with _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _ | _ | _⟩ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _ <;> rfl
  mark_point h v y := by rcases h with _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _ | _ | _⟩ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _ <;> rfl
  point_local h v v' e := by
    rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
      simp only [Hd.needs, Hd.pieces, Hd.starts, Hd.keys, Hd.prior, Sum.elim_inl, Sum.elim_inr, List.nil_append, List.cons_append, List.forall_mem_cons,
        if_true, Bool.false_eq_true, if_false] at e <;>
      simp only [Hd.point, piece, keysAt, chainAt, Sum.elim_inl, Sum.elim_inr, id, e, if_true, Bool.false_eq_true, if_false]
  view_local b v v' e := by
    cases b with
    | sent pid S p a K =>
      simp only [Look.reads, List.forall_mem_cons, List.forall_mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at e
      simp only [Look.view, e.1, nonceAt]
      refine congrArg (Prod.mk _) (congrArg (Option.map · _) (funext fun pad => funext fun t => ?_))
      simp only [below]; split_ifs with h
      · rw [e.2 t h]
      · rfl
    | _ => simp only [Look.reads, List.forall_mem_cons] at e; simp only [Look.view, nonceAt, e]
  holds_local t v v' e := by
    cases t <;> simp only [Test.uses, Hd.pieces, List.forall_mem_cons] at e <;> simp only [Test.Holds, piece, e, imp_self]
end Ogive.Pairs.Sym
