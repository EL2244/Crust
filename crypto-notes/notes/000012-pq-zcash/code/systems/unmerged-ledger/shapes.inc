  if (n == 2 && dense) return {24, 8, 14, 31, false, 5};
  if (n == 2 && !dense) return {16, 13, 14, 33, true, 5};
  if (n == 4 && dense) return {16, 13, 14, 33, false, 5};
  if (n == 4 && !dense) return {40, 8, 15, 47, true, 6};
  if (n == 8 && dense) return {40, 8, 15, 47, false, 6};
  if (n == 8 && !dense) return {40, 8, 15, 47, true, 6};
  if (n == 16 && dense) return {56, 11, 17, 78, false, 6};
  if (n == 16 && !dense) return {56, 11, 17, 78, true, 6};
