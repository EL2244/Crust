import Graupel.Statement.Table
/-! # Graupel with no key cycle: the list of keys and rows

The table of this form lies under 39 large keys and the opening key ok. This file is the data file
code/calc/graupel/_acyclic_keys.txt, line by line: the names of the keys in their order, the 135 switches, the 48 seed
rows, the five conjugate rows and the row of Γ. The primes are those of Graupel/Statement/Rings. The 24 rows in the
smaller ring under ok are those of Graupel/Statement/Table, and Statement/Table adds them. The digest of the list, the
names and numbers of rows and the calls of the circuit are not part of this file. -/
namespace Graupel.Acyclic

/-- The keys, by their names in the list and in its order. -/
inductive KeyName
  | A0 | A1 | K0 | K1 | K2 | K3 | K4 | K5 | K6 | K7 | K8 | K9 | L0 | L1 | L2 | L3 | L4 | L5 | L6 | L7 | L8
  | M1 | M2 | M3 | M4 | M5 | M6 | M7 | M8 | T1 | T2 | T3 | W | U | S1 | S2 | S3 | S4 | S5 | ok
  deriving DecidableEq
/-- The place of a key in the order, from 0. The opening key has the place 39. -/
def KeyName.place (n : KeyName) : ℕ := n.ctorIdx
/-- What a switch encrypts of its source key: the key itself (a carry), its square or its image under an automorphism. -/
inductive Form | same | square | image (m : Automorphism)
  deriving DecidableEq
/-- A switch from a form of the key source to the key target. It names its level, its special primes and the first
prime of each digit. The level l stands for the first l primes of the chain, and a prime is given by its place there, from 0. -/
structure Switch where (source : KeyName) (form : Form) (target : KeyName) (level : ℕ) (special digits : List ℕ)
/-- The 135 switches. -/
def switches : List Switch := [
  ⟨.A0, .same, .A1, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A0, .image (449, 0, 0, 0), .A1, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A0, .image (385, 0, 0, 0), .A1, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A0, .image (321, 0, 0, 0), .A1, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A1, .same, .K0, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A1, .image (257, 2, 3, 5), .K0, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A1, .image (257, 0, 0, 0), .K0, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.A1, .image (1, 2, 3, 5), .K0, 29, [32, 31, 29, 30, 33], [0, 5, 9, 14, 19, 24]⟩,
  ⟨.K0, .same, .K1, 28, [32, 31, 29, 30, 33, 28], [0, 6, 11, 16, 22]⟩,
  ⟨.K0, .square, .K1, 28, [32, 31, 29, 30, 33, 28], [0, 6, 11, 16, 22]⟩,
  ⟨.K1, .same, .K2, 27, [32, 31, 29, 30, 33, 28, 27], [0, 7, 13, 19]⟩,
  ⟨.K1, .square, .K2, 27, [32, 31, 29, 30, 33, 28, 27], [0, 7, 13, 19]⟩,
  ⟨.K2, .same, .K3, 26, [32, 31, 29, 30, 33, 28, 26], [0, 7, 13, 19]⟩,
  ⟨.K2, .square, .K3, 26, [32, 31, 29, 30, 33, 28, 26], [0, 7, 13, 19]⟩,
  ⟨.K3, .same, .K4, 25, [32, 31, 29, 30, 33, 28, 26, 25, 27], [0, 8, 16]⟩,
  ⟨.K3, .square, .K4, 25, [32, 31, 29, 30, 33, 28, 26, 25, 27], [0, 8, 16]⟩,
  ⟨.K4, .same, .K5, 24, [32, 31, 29, 30, 33, 28, 26, 25, 24], [0, 8, 16]⟩,
  ⟨.K4, .square, .K5, 24, [32, 31, 29, 30, 33, 28, 26, 25, 24], [0, 8, 16]⟩,
  ⟨.K5, .same, .K6, 23, [32, 31, 29, 30, 33, 28, 26, 25], [0, 8, 15]⟩,
  ⟨.K5, .square, .K6, 23, [32, 31, 29, 30, 33, 28, 26, 25], [0, 8, 15]⟩,
  ⟨.K3, .same, .K7, 23, [32, 31, 29, 30, 33, 28, 26, 25], [0, 8, 15]⟩,
  ⟨.K3, .square, .K7, 22, [32, 31, 29, 30, 33, 28, 26, 25], [0, 7, 14]⟩,
  ⟨.K6, .same, .K7, 22, [32, 31, 29, 30, 33, 28, 26, 25, 23, 22, 24, 27], [0, 11]⟩,
  ⟨.K6, .square, .K7, 22, [32, 31, 29, 30, 33, 28, 26, 25, 23, 22, 24, 27], [0, 11]⟩,
  ⟨.K7, .same, .K8, 21, [32, 31, 29, 30, 33, 28, 26, 25, 23, 21, 22, 24], [0, 10]⟩,
  ⟨.K7, .square, .K8, 21, [32, 31, 29, 30, 33, 28, 26, 25, 23, 21, 22, 24], [0, 10]⟩,
  ⟨.K8, .same, .K9, 20, [32, 31, 29, 30, 33, 28, 26, 25, 23, 21, 20], [0, 10]⟩,
  ⟨.K8, .square, .K9, 20, [32, 31, 29, 30, 33, 28, 26, 25, 23, 21, 20], [0, 10]⟩,
  ⟨.K9, .same, .L0, 19, [32, 31, 29, 30, 33, 28, 26, 25, 23, 21, 20], [0, 10]⟩,
  ⟨.K9, .square, .L0, 19, [32, 31, 29, 30, 33, 28, 26, 25, 23, 21, 20], [0, 10]⟩,
  ⟨.L0, .same, .L1, 18, [32, 31, 29, 30, 33, 18, 28, 26, 25, 23, 21], [0, 9]⟩,
  ⟨.L0, .square, .L1, 18, [32, 31, 29, 30, 33, 18, 28, 26, 25, 23, 21], [0, 9]⟩,
  ⟨.L1, .same, .L2, 18, [32, 31, 29, 30, 33, 18, 28, 26, 25, 23], [0, 9]⟩,
  ⟨.L1, .square, .L2, 18, [32, 31, 29, 30, 33, 18, 28, 26, 25, 23], [0, 9]⟩,
  ⟨.L2, .same, .L3, 16, [32, 31, 29, 30, 33, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19, 22, 24, 27], [0]⟩,
  ⟨.L2, .square, .L3, 16, [32, 31, 29, 30, 33, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19, 22, 24], [0]⟩,
  ⟨.L2, .image (1, 0, 2, 0), .L3, 16, [32, 31, 29, 30, 33, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19, 22, 24, 27], [0]⟩,
  ⟨.L2, .image (1, 0, 4, 0), .L3, 16, [32, 31, 29, 30, 33, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19, 22, 24, 27], [0]⟩,
  ⟨.L3, .same, .L4, 16, [32, 31, 29, 30, 33, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19, 22, 24], [0]⟩,
  ⟨.L3, .square, .L4, 16, [32, 31, 29, 30, 33, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19, 22, 24], [0]⟩,
  ⟨.L1, .same, .L5, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14, 28], [0]⟩,
  ⟨.L4, .same, .L5, 15, [32, 31, 29, 30, 33, 15, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19], [0]⟩,
  ⟨.L4, .square, .L5, 15, [32, 31, 29, 30, 33, 15, 17, 16, 18, 28, 26, 25, 23, 21, 20, 19], [0]⟩,
  ⟨.L5, .same, .L6, 14, [32, 31, 29, 30, 33, 15, 17, 16, 18, 14, 28, 26, 25, 23, 21], [0]⟩,
  ⟨.L5, .square, .L6, 14, [32, 31, 29, 30, 33, 15, 17, 16, 18, 14, 28, 26, 25, 23, 21], [0]⟩,
  ⟨.L5, .image (5, 0, 0, 0), .L6, 14, [32, 31, 29, 30, 33, 15, 17, 16, 18, 14, 28, 26, 25, 23], [0]⟩,
  ⟨.L6, .same, .L7, 14, [32, 31, 29, 30, 33, 15, 17, 16, 18, 14, 28, 26, 25, 23, 21], [0]⟩,
  ⟨.L6, .square, .L7, 14, [32, 31, 29, 30, 33, 15, 17, 16, 18, 14, 28, 26, 25, 23, 21], [0]⟩,
  ⟨.L7, .same, .L8, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.L7, .image (25, 0, 4, 0), .L8, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.L7, .image (113, 0, 2, 0), .L8, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.L7, .square, .L8, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13], [0]⟩,
  ⟨.L7, .image (1, 0, 2, 0), .L8, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.L7, .image (1, 0, 4, 0), .L8, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.L8, .same, .M1, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.L8, .image (1, 0, 0, 1), .M1, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.L8, .image (1, 0, 0, 2), .M1, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.L8, .image (1, 0, 0, 3), .M1, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.L8, .image (1, 0, 0, 4), .M1, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.M1, .same, .M2, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M1, .image (5, 0, 0, 0), .M2, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M1, .image (1, 0, 0, 5), .M2, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.M1, .image (5, 0, 0, 5), .M2, 9, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.M2, .same, .M3, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M2, .image (25, 0, 0, 0), .M3, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M2, .image (113, 0, 0, 0), .M3, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M2, .image (265, 0, 0, 0), .M3, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M3, .same, .M4, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M3, .image (481, 0, 0, 0), .M4, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M3, .image (449, 0, 0, 0), .M4, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M3, .image (417, 0, 0, 0), .M4, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M4, .same, .M5, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M4, .image (385, 0, 0, 0), .M5, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M4, .image (257, 0, 0, 0), .M5, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M4, .image (129, 0, 0, 0), .M5, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M4, .image (511, 0, 0, 0), .M5, 12, [32, 31, 29, 30, 33, 12, 15, 17, 16, 18, 13, 14], [0]⟩,
  ⟨.M5, .same, .M6, 11, [32, 31, 29, 30, 33, 12, 15, 17, 16, 11, 18], [0]⟩,
  ⟨.M5, .square, .M6, 11, [32, 31, 29, 30, 33, 12, 15, 17, 16, 11, 18], [0]⟩,
  ⟨.L8, .same, .M7, 10, [32, 31, 29, 30, 33, 12, 15, 17, 16, 11, 10], [0]⟩,
  ⟨.L8, .image (5, 0, 0, 0), .M7, 10, [32, 31, 29, 30, 33, 12, 15, 17, 16, 11, 10], [0]⟩,
  ⟨.M5, .same, .M7, 9, [32, 31, 29, 30, 33, 12, 9, 15, 17], [0]⟩,
  ⟨.M5, .image (511, 0, 0, 0), .M7, 9, [32, 31, 29, 30, 33, 12, 9, 15, 17], [0]⟩,
  ⟨.M5, .image (1, 2, 0, 0), .M7, 9, [32, 31, 29, 30, 33, 12, 9, 15, 17], [0]⟩,
  ⟨.M5, .image (511, 2, 0, 0), .M7, 9, [32, 31, 29, 30, 33, 12, 9, 15, 17], [0]⟩,
  ⟨.M6, .same, .M7, 10, [32, 31, 29, 30, 33, 12, 15, 17, 16, 11], [0]⟩,
  ⟨.M6, .square, .M7, 10, [32, 31, 29, 30, 33, 12, 15, 17, 16, 11], [0]⟩,
  ⟨.L7, .image (1, 0, 4, 0), .M8, 9, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.M7, .same, .M8, 10, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.M7, .square, .M8, 10, [32, 31, 29, 30, 33, 12, 15, 17, 16], [0]⟩,
  ⟨.M8, .same, .T1, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.M8, .image (5, 0, 0, 0), .T1, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.M8, .image (25, 0, 0, 0), .T1, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.M8, .image (125, 0, 0, 0), .T1, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.M8, .image (511, 0, 0, 0), .T1, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.M8, .image (487, 0, 0, 0), .T1, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.M8, .image (507, 0, 0, 0), .T1, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.M8, .image (387, 0, 0, 0), .T1, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.T1, .same, .T2, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.T1, .image (113, 0, 0, 0), .T2, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.T1, .image (481, 0, 0, 0), .T2, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.T1, .image (81, 0, 0, 0), .T2, 7, [32, 31, 29, 30, 33, 12, 9, 15], [0]⟩,
  ⟨.T2, .same, .T3, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T2, .image (449, 0, 0, 0), .T3, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T2, .image (385, 0, 0, 0), .T3, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T2, .image (321, 0, 0, 0), .T3, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T3, .same, .W, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T3, .image (257, 0, 0, 0), .W, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T3, .image (511, 0, 0, 0), .W, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T3, .image (255, 0, 0, 0), .W, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.T1, .same, .U, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.W, .same, .U, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.W, .square, .U, 7, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.U, .same, .S1, 6, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.U, .image (1, 0, 0, 1), .S1, 6, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.U, .image (1, 0, 0, 2), .S1, 6, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.U, .image (1, 0, 0, 3), .S1, 6, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.U, .image (1, 0, 0, 4), .S1, 6, [32, 31, 29, 30, 33, 12, 9], [0]⟩,
  ⟨.S1, .same, .S2, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S1, .image (1, 2, 0, 0), .S2, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S1, .image (1, 0, 0, 5), .S2, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S1, .image (1, 2, 0, 5), .S2, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S2, .same, .S3, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S2, .image (1, 0, 2, 0), .S3, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S2, .image (1, 0, 4, 0), .S3, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S3, .same, .S4, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S3, .image (257, 2, 3, 5), .S4, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S3, .image (257, 0, 0, 0), .S4, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S3, .image (1, 2, 3, 5), .S4, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S4, .same, .S5, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S4, .image (385, 0, 0, 0), .S5, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S4, .image (449, 0, 0, 0), .S5, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.S4, .image (321, 0, 0, 0), .S5, 6, [32, 31, 29, 30, 33, 12], [0]⟩,
  ⟨.W, .same, .ok, 6, [29, 30], [0, 1, 2, 3, 4, 5]⟩,
  ⟨.S5, .same, .ok, 6, [29, 30], [0, 1, 2, 3, 4, 5]⟩,
  ⟨.S5, .image (481, 0, 0, 0), .ok, 6, [29, 30], [0, 1, 2, 3, 4, 5]⟩]

/-- What a row encrypts: a form of an earlier key, the seed value w_r / tp, a map of the conjugate of the signing key,
or Γ. -/
inductive Kind | switch (source : KeyName) (form : Form) | seed (r : Fin 48) | sbar (i : Fin 5) | gamma
  deriving DecidableEq
/-- A row in the larger ring: what it encrypts, the key under which it lies, its level l (its modulus holds the first l primes of the chain and its special primes),
the places of its special primes and, for a switch, the primes of its digit. -/
structure Row where (holds : Kind) (under : KeyName) (level : ℕ) (special digit : List ℕ)
/-- A switch has one row for each digit, which runs from its first prime to the first prime of the next digit. -/
def Switch.rows (k : Switch) : List Row := (k.digits.zip (k.digits.tail ++ [k.level])).map fun d =>
  ⟨.switch k.source k.form, k.target, k.level, k.special, (chainPrimes.take d.2).drop d.1⟩
/-- All rows in the larger ring, in the order of the table. -/
def rows : List Row := switches.flatMap Switch.rows ++ (List.finRange 48).map (⟨.seed ·, .A0, 29, [], []⟩) ++
  (List.finRange 5).map (⟨.sbar ·, .W, 8, [], []⟩) ++ [⟨.gamma, .U, 6, [], []⟩]
/-- The rows under the key at the place j. -/
def rowsUnder (j : ℕ) : List Row := rows.filter (·.under.place = j)
/-- The special primes of a row. -/
def Row.specials (r : Row) : List ℕ := r.special.map chainPrime
/-- The primes of a row's modulus. -/
def Row.primes (r : Row) : List ℕ := chainPrimes.take r.level ++ r.specials
/-- The modulus of a row. -/
def Row.Q (r : Row) : ℕ := r.primes.prod
/-- The modulus M_j: the product of all primes that the rows under the key at the place j use. -/
def keyModulus (j : ℕ) : ℕ := (chainPrimes.filter fun p => (rowsUnder j).any (p ∈ ·.primes)).prod

/-- **The rule of order:** each switch goes to a later key. -/
def Ordered (l : List Switch) : Prop := ∀ k ∈ l, k.source.place < k.target.place
/-- The list keeps the rule of order, and it has these counts. There are 135 switches with 238 rows, 22 keys
are squared, and 292 rows lie in the larger ring, 18 of them under ok with the modulus of the lock rows. The primes of a
row are distinct. Each large key has between 1 and 48 rows, whose moduli divide M_j. Each M_j divides the product M of all 34
primes, seven keys use all of M, and the other 32 have less than 2 ^ 905. -/
def Counts : Prop := Ordered switches ∧ switches.length = 135 ∧ (switches.flatMap Switch.rows).length = 238 ∧
  ((switches.filter (·.form = .square)).map (·.source)).dedup.length = 22 ∧ rows.length = 292 ∧
  (rowsUnder 39).length = 18 ∧ (∀ r ∈ rowsUnder 39, r.Q = lockModulus) ∧ (∀ r ∈ rows, r.primes.Nodup ∧ r.under.place < 40) ∧
  (∀ j < 39, 0 < (rowsUnder j).length ∧ (rowsUnder j).length ≤ 48 ∧ (∀ r ∈ rowsUnder j, r.Q ∣ keyModulus j) ∧
    keyModulus j ∣ chainPrimes.prod ∧ (keyModulus j = chainPrimes.prod ∨ keyModulus j < 2 ^ 905)) ∧
  ((List.range 39).filter fun j => keyModulus j = chainPrimes.prod).length = 7
end Graupel.Acyclic
