import NistP.Small.Check.ExtraText
/-! # verify_multiples as text: the call and its inputs (part of the statements) -/
namespace NistP.Small.Extra
open NistP.Edge NistP.Edge.Sym Text

/-- c multiples and a digest of n bytes.  The key, the digest, r and s lie as for verify, the other multiples behind the tables, nine words a coordinate. -/
def multiplesForm (D : Dump) (c n : Nat) : Form :=
  let s := D.form.size
  let at' := 72 + D.words 0
  ⟨s!"call11_{c}_{n}", s!"fastp_verify_multiples(&c, &e, &w, points, {c}, digest, {n}u, signature)",
    [("points", 2 * s * c, (0, 27, s) :: (s, 36, s) :: (List.range (2 * c - 2)).map fun j => (s * (2 + j), at' + 9 * j, s)), ("digest", n, [(0, 18, n)]), ("signature", 2 * s, [(0, 45, s), (s, 54, s)])],
    "own", 0, 0, D.words 0, 18 * (c - 1),
    [97, 23, 3, 25, 8, 10, 13, 14, 6, 11, 7, 100 + n] ++ (if D.windows = 0 then [] else [24]) ++ (if D.has 3 || D.has 6 then [15, 16, 18] else []) ++ (List.range' 27 11).filter fun i => (pieceOf i).1 == c⟩

def multiplesGiven (D : Dump) (c n : Nat) : List Given :=
  ([2, 3, 4, 5, 6].flatMap fun h => Dump.bytesGiven (9 * h) h (if h = 2 then n else D.form.size)) ++
    ((List.range (2 * c - 2)).flatMap fun j => Dump.bytesGiven (72 + D.words 0 + 9 * j) (62 + j) D.form.size) ++ Seam.publicGiven D (fun _ => 72) 1

end NistP.Small.Extra
